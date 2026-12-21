import ColdStartV13.VisitCachedTraversalBudget

/-!
# Charged physical step with the generated projection cache

For supplied Gaussian realizations, this is the actual composition:
length draw, exact projection weight generation, rank-one conditioning,
cache-backed gradient traversal, and impulse/refresh. Distributional
claims and the high-condition-number fallback are not part of this file.
-/

namespace ColdStartV13.VisitFullArithmeticCore

open VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic
open VisitVectorArithmetic VisitOuterArithmetic VisitProjectionWeights VisitProjectionCache
open VisitCacheController VisitCachedTraversalBudget Precision VisitGrid VisitChargedTraversal

noncomputable section

def physicalCoreRun {p d : ℕ} (q L ξ : ℝ) (k : ℕ) (X P : Vec d)
    (gradient : Vec d → Vec d) (g₁ g₂ : ℝ) (base : List (Vec d))
    (fresh : Noise p d) (G₀ Gref : Vec d) : Exec ((Vec d × Vec d) × Call) :=
  (lengthRun (1/16) g₁ g₂).thenDo fun s =>
    (opMul (1/2) s).thenDo fun b =>
      (prepareCacheRun (p:=p) (k+1) P s base).thenDo fun (Z,table) =>
        (cachePhysicalRun q L k X Z gradient table fresh).thenDo fun F =>
          (outerStepRun X P F.value G₀ Gref b ξ).thenDo fun step =>
            Exec.pure (step,F.trace)

theorem physicalCoreRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L ξ : ℝ) (k : ℕ) (X P : Vec d)
    (gradient : Vec d → Vec d) (g₁ g₂ : ℝ) (base : List (Vec d))
    (fresh : Noise p d) (G₀ Gref : Vec d) :
    (physicalCoreRun q L ξ k X P gradient g₁ g₂ base fresh G₀ Gref).value =
      (let s := sampleLength (1/16) g₁ g₂
       let ws := physicalWeights p (k+1)
       let conditioned := conditionalArray P (projectionDirection s (ws.map Prod.snd)) base
       let (Z,table) := cacheFromProjected ws conditioned
       let F := physicalTraverse q L k X Z gradient (cacheNoise table fresh)
       (outerStep X P F.value G₀ Gref ((1/2)*s) ξ,F.trace)) := by
  simp only [physicalCoreRun, Exec.thenDo, Exec.pure, lengthRun_exact, opMul, prepareCacheRun_exact hp,
    cachePhysicalRun_exact hp, outerStepRun_exact]

private theorem weightPrep_le {p : ℕ} (hp : 4 ≤ p) :
    weightPrepCap p ≤ 32*(((2^p)^4:ℕ)^3) := by
  let M := (2^p:ℕ)
  let n := M^4
  have hM16 : 16 ≤ M := by
    dsimp [M]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hM : 1 ≤ M := by omega
  have hn : 16 ≤ n := hM16.trans (Nat.le_self_pow (by decide) _)
  have hN2 : M^2 ≤ n := Nat.pow_le_pow_right hM (by decide)
  have hpM : p ≤ M := by
    unfold M
    clear hp hM16 hM hn hN2 n M
    induction p with
    | zero => simp
    | succ p ih =>
      have hh : 0 < (2^p:ℕ) := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  have hp' : p ≤ n := hpM.trans (Nat.le_self_pow (by decide) _)
  have hG : gridN p ≤ n := (Nat.sub_le ..).trans ((Nat.div_le_self ..).trans hN2)
  have hn12 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hn23 : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have ha : 6*gridN p*M^2 ≤ 6*n^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hG) hN2).trans_eq (by ring)
  have hb : 6*gridN p*M^2+7 ≤ 13*n^2 := by omega
  have hc : gridN p*(6*gridN p*M^2+7) ≤ 13*n^3 :=
    (Nat.mul_le_mul hG hb).trans_eq (by ring)
  change 6*p+gridN p*(6*gridN p*M^2+7)+M^2+11 ≤ 32*n^3
  omega

private theorem preparationBudget {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) :
    let p := s*A
    let c := ((2^p)^2+1:ℕ)
    let T := (physicalWeights p (K/2)).length
    2*(c*weightPrepCap p)+4*T+5+d*(5*(T+2)+1) ≤ d*n A K^K := by
  dsimp only
  let p := s*A
  let M := (2^p:ℕ)
  let m := n A K
  let H := K/2
  let c := M^2+1
  let T := (physicalWeights p H).length
  have hp : 4 ≤ p := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hm : m = M^4 := by unfold m n M p; rw [M₀_dyadic hdy]
  have hM : 16 ≤ M := by unfold M; simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hm2 : 4096 ≤ m := (show 4096 ≤ 16^4 by decide).trans
    ((Nat.pow_le_pow_left hM 4).trans_eq hm.symm)
  have hm1 : 1 ≤ m := by omega
  have hH1 : 1 ≤ H := by unfold H; omega
  have hH : H ≤ m := (Nat.div_le_self ..).trans
    ((Nat.le_self_pow (by omega : A ≠ 0) K).trans (Nat.le_self_pow (by decide) _))
  have hc : c ≤ m := by
    have h1 : 1 ≤ M^2 := Nat.pow_pos (by omega)
    have h2 : 2 ≤ M^2 := (show 2 ≤ M by omega).trans (Nat.le_self_pow (by decide) _)
    have h3 := Nat.mul_le_mul_left (M^2) h2
    rw [hm, show M^4 = M^2*M^2 by ring]
    unfold c
    omega
  have hT : T ≤ m^(H+1) := calc
    _ ≤ (H-1)*c^(H-1+1) := physicalWeights_length_bound p H
    _ ≤ m*m^H := by
      rw [Nat.sub_add_cancel hH1]
      exact Nat.mul_le_mul ((Nat.sub_le _ _).trans hH) (Nat.pow_le_pow_left hc _)
    _ = _ := by ring
  have hbig : 32 ≤ K := (show 32 ≤ A^2 by nlinarith).trans hcut
  have hx : 2*(c*weightPrepCap p) ≤ 64*m^4 := by
    have h := weightPrep_le hp
    have h' : weightPrepCap p ≤ 32*m^3 := by rw [hm]; exact h
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc h')).trans_eq (by ring)
  have ht : d*T ≤ d*m^(K-1) :=
    Nat.mul_le_mul_left _ (hT.trans (Nat.pow_le_pow_right hm1 (by unfold H; omega)))
  have hT' : T ≤ d*T := Nat.le_mul_of_pos_left _ hd
  have hX : m^4 ≤ d*m^(K-1) := (Nat.pow_le_pow_right hm1 (by omega)).trans
    (Nat.le_mul_of_pos_left _ hd)
  have hd' : d ≤ d*m^(K-1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos hm1)
  have hc' : 1 ≤ d*m^(K-1) := hd.trans hd'
  have hh : 128*(d*m^(K-1)) ≤ d*m^K := calc
    _ = (d*m^(K-1))*128 := by ring
    _ ≤ (d*m^(K-1))*m := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
  change 2*(c*weightPrepCap p)+4*T+5+d*(5*(T+2)+1) ≤ d*m^K
  rw [show d*(5*(T+2)+1)=5*(d*T)+11*d by ring]
  omega

theorem physicalCoreRun_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (ξ : ℝ) (X P : Vec d)
    (gradient : Vec d → Vec d) (g₁ g₂ : ℝ) (base : List (Vec d))
    (hbase : base.length = (physicalWeights (s*A) (K/2)).length+2)
    (fresh : Noise (s*A) d) (G₀ Gref : Vec d) :
    (physicalCoreRun (q A K) (bits A K s) ξ (K/2-1) X P gradient g₁ g₂ base fresh G₀ Gref).tape.length ≤
      3*d*n A K^K := by
  have hp : 1 ≤ s*A := by
    have hs := exponent_ge_four hK hdy
    exact Nat.mul_pos (by omega) (by omega)
  have hk : K/2-1+1 = K/2 := Nat.sub_add_cancel (by omega)
  let p := s*A
  let g := (lengthRun (1/16) g₁ g₂).value
  let k := K/2-1
  let C := prepareCacheRun (p:=p) (K/2) P g base
  let F := cachePhysicalRun (q A K) (bits A K s) k X C.value.1 gradient C.value.2 fresh
  have hC0 := prepareCacheRun_count hp (K/2) P g base
  rw [hbase] at hC0
  have hcountC : C.tape.length ≤ d*n A K^K := hC0.trans (preparationBudget hA hK hdy hcut hd)
  have hcountF : F.tape.length ≤ d*n A K^K :=
    cachePhysicalRun_count hA hK hdy hcut hd _ _ gradient _ _ (prepareCacheRun_size hp _ _ _ _)
  let b := (1/2)*g
  have hg := outerStepRun_count X P F.value.value G₀ Gref b ξ
  have hn : 16 ≤ n A K := hK.trans ((Nat.le_self_pow (by omega : A ≠ 0) K).trans
    (Nat.le_self_pow (by decide) _))
  have hnK : 27 ≤ n A K^K := by
    have h2 : 2 ≤ K := by omega
    exact (show 27 ≤ 16^2 by decide).trans
      ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by omega) h2))
  have hdN := Nat.mul_le_mul_left d hnK
  simp only [physicalCoreRun, Exec.thenDo, Exec.pure, lengthRun_count, opMul, List.length_append,
    List.append_nil, List.length_cons, List.length_nil, hk]
  change 12+(1+(C.tape.length+(F.tape.length+
    (outerStepRun X P F.value.value G₀ Gref b ξ).tape.length))) ≤ _
  rw [Nat.mul_assoc]
  omega

end
end ColdStartV13.VisitFullArithmeticCore
