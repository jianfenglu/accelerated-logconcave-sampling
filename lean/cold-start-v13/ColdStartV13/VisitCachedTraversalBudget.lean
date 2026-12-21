import ColdStartV13.VisitCacheVisitBudget

/-!
# Arithmetic slack for the cache-backed physical traversal

The coarse visit bound is safe even when charging the maximum cache scan
at every visit. The proof uses the two distinct branching rates, C≈M²
for physical projected slots and fan≤M⁵ for the total reference-and-output
visits. Bounding both by fan would lose the schedule.
-/

namespace ColdStartV13.VisitCachedTraversalBudget

open Precision VisitProjectionWeights VisitGrid VisitScales VisitController VisitPackedScope
open VisitCacheController VisitCacheVisitBudget VisitProjectionCache VisitChargeBounds
open VisitChargedTraversal VisitTraversalSetup VisitVectorArithmetic VisitRuleArithmetic
open VisitArithmetic VisitDenseArithmetic VisitTableArithmetic VisitOuterArithmetic

noncomputable section

theorem cachedTraversalBudget {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (entries : ℕ)
    (he : entries ≤ (physicalWeights (s*A) (K/2)).length) :
    d*n A K^8+
      (d*n A K^7+(1+entries*(10*(K/2)+1)))*VisitCost.fan (2^(s*A)) (K/2)^(K/2) ≤
      d*n A K^K := by
  let p := s*A
  let M := (2^p:ℕ)
  let H := K/2
  let C := M^2+1
  let f := VisitCost.fan M H
  let m := n A K
  have hH1 : 1 ≤ H := by unfold H; omega
  have hM0 : M₀ A K = M := M₀_dyadic hdy
  have hm : m = M^4 := by unfold m n; rw [hM0]
  have hK_M : K ≤ M := (Nat.le_self_pow (by omega : A ≠ 0) K).trans_eq hM0
  have hM : 16 ≤ M := hK.trans hK_M
  have hM1 : 1 ≤ M := by omega
  have hm16 : 4096 ≤ m := (show 4096 ≤ 16^4 by decide).trans
    ((Nat.pow_le_pow_left hM 4).trans_eq hm.symm)
  have hm1 : 1 ≤ m := by omega
  have hhM : H ≤ K := Nat.div_le_self _ _
  have hH : H ≤ m := (hhM.trans hK_M).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) M).trans_eq hm.symm)
  have hC : C ≤ 2*M^2 := by
    have hl : 1 ≤ M^2 := Nat.pow_pos (by omega)
    unfold C
    omega
  have hEntry : entries ≤ H*C^H := by
    apply he.trans
    have hh := physicalWeights_length_bound p H
    change _ ≤ (H-1)*C^(H-1+1) at hh
    rw [Nat.sub_add_cancel hH1] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have hKsq : 11*K ≤ M := (Nat.mul_le_mul_right _ (by omega : 11 ≤ K)).trans
    ((Nat.pow_two K).symm.le.trans ((Nat.pow_le_pow_right (by omega : 1 ≤ K)
      (show 2 ≤ A by omega)).trans_eq hM0))
  have hf : f ≤ M^5 := calc
    _ ≤ 11*K*M^4 := VisitCost.fan_le hM1 (by omega) hhM
    _ ≤ M*M^4 := Nat.mul_le_mul_right _ hKsq
    _ = _ := by ring
  have hCf : (C*f)^4 ≤ M^29 := calc
    _ ≤ ((2*M^2)*(M^5))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul hC hf) _
    _ = 16*M^28 := by ring
    _ ≤ M*M^28 := Nat.mul_le_mul_right _ hM
    _ = _ := by ring
  have hs4 := exponent_ge_four hK hdy
  have hK8 : K % 8 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [hdy]
    exact Nat.pow_dvd_pow 2 (show 3 ≤ s by omega)
  have hK4 : K % 4 = 0 := Nat.mod_eq_zero_of_dvd (four_dvd hK hdy)
  have hKbig : 128 ≤ K := (show 128 ≤ A^2 by nlinarith).trans hcut
  have hP : (C*f)^H ≤ m^(K-7) := calc
    _ = ((C*f)^4)^(K/8) := by rw [← pow_mul]; congr 1; unfold H; omega
    _ ≤ (M^29)^(K/8) := Nat.pow_le_pow_left hCf _
    _ = M^(29*(K/8)) := by rw [pow_mul]
    _ ≤ M^(4*(K-7)) := Nat.pow_le_pow_right hM1 (by omega)
    _ = _ := by rw [hm, pow_mul]
  have hf3 : f^H ≤ m^(3*(K/4)) := by
    unfold f H m n
    rw [← hM0, M₀]
    exact VisitCost.fan_pow_le (by omega) hK4 (by omega)
  have hf' : f^H ≤ m^(K-10) := hf3.trans (Nat.pow_le_pow_right hm1 (by omega))
  have hRaw : H*(10*H+1) ≤ m^3 := by
    have h1 : 10*H+1 ≤ m^2 := by
      have h := Nat.mul_le_mul_right m (show 11 ≤ m by omega)
      rw [pow_two]
      omega
    exact (Nat.mul_le_mul hH h1).trans_eq (by ring)
  have hLookup : entries*(10*H+1)*f^H ≤ m^(K-4) := calc
    _ ≤ H*C^H*(10*H+1)*f^H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hEntry)
    _ = (H*(10*H+1))*(C*f)^H := by rw [mul_pow]; ring
    _ ≤ m^3*m^(K-7) := Nat.mul_le_mul hRaw hP
    _ = _ := by rw [← pow_add, show 3+(K-7)=K-4 by omega]
  have hVisit : d*m^7*f^H ≤ d*m^(K-3) :=
    (Nat.mul_le_mul_left _ hf').trans_eq (by rw [mul_assoc, ← pow_add, show 7+(K-10)=K-3 by omega])
  have hWholeCache : (1+entries*(10*H+1))*f^H ≤ 2*(d*m^(K-3)) := by
    rw [Nat.add_mul, one_mul]
    have hT : m^(K-4) ≤ d*m^(K-3) := (Nat.pow_le_pow_right hm1 (by omega)).trans
      (Nat.le_mul_of_pos_left _ hd)
    have hT' : f^H ≤ d*m^(K-3) := (hf'.trans (Nat.pow_le_pow_right hm1 (by omega))).trans
      (Nat.le_mul_of_pos_left _ hd)
    omega
  have hInit : d*m^8 ≤ d*m^(K-3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 (by omega))
  change d*m^8+(d*m^7+(1+entries*(10*H+1)))*f^H ≤ d*m^K
  rw [Nat.add_mul]
  calc
    _ ≤ 4*(d*m^(K-3)) := by omega
    _ = d*(m^(K-3)*4) := by ring
    _ ≤ d*(m^(K-3)*m^3) := by
      have h4 : 4 ≤ m^3 := (show 4 ≤ m by omega).trans (Nat.le_self_pow (by decide) _)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (show 3 ≤ K by omega)]

private theorem sizeAux {p : ℕ} (hp : 4 ≤ p) :
    let M := (2^p:ℕ)
    let m := M^4
    4096 ≤ m ∧ M^2 ≤ m ∧ p ≤ m ∧ gridN p ≤ m ∧ M^2+1 ≤ 2*m := by
  dsimp only
  have hM : 16 ≤ (2^p:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hBig : 4096 ≤ ((2^p)^4:ℕ) :=
    (show 4096 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left hM 4)
  have h1 : (2^p)^2 ≤ ((2^p)^4:ℕ) :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : p ≤ (2^p:ℕ) := by
    clear hp hBig h1 hM
    induction p with
    | zero => simp
    | succ b ih =>
      have hu : 0 < (2^b:ℕ) := by positivity
      rw [pow_succ]
      omega
  have h3 : p ≤ ((2^p)^4:ℕ) := h2.trans (Nat.le_self_pow (by decide) _)
  have h4 : gridN p ≤ ((2^p)^4:ℕ) :=
    (Nat.sub_le ..).trans ((Nat.div_le_self ..).trans h1)
  exact ⟨hBig,h1,h3,h4,by omega⟩

/-- An explicit polynomial bound that includes the endpoint additions to the rule. -/
private theorem ruleAux {p i : ℕ} (hp : 4 ≤ p) (hi : i ≤ (2^p)^2) :
    6*p+gridN p*(6*gridN p*i+7)+i+11 ≤ 32*(((2^p)^4:ℕ)^3) := by
  let m := (((2^p)^4):ℕ)
  obtain ⟨hm,hm2,hp',hg, _⟩ := sizeAux hp
  have hi' : i ≤ m := hi.trans hm2
  have hm1 : 1 ≤ m := by omega
  have hm12 : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have hm23 : m^2 ≤ m^3 := Nat.pow_le_pow_right hm1 (by decide)
  have ha : 6*gridN p*i ≤ 6*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hg) hi').trans_eq (by ring)
  have hb : 6*gridN p*i+7 ≤ 13*m^2 := by omega
  have hc : gridN p*(6*gridN p*i+7) ≤ 13*m^3 :=
    (Nat.mul_le_mul hg hb).trans_eq (by ring)
  change _ ≤ 32*m^3
  have hp'' : p ≤ m := hp'
  omega

private theorem setupAux {d n M p H : ℕ} (hd : 1 ≤ d) (hN : 4096 ≤ n) (hM : M^2 ≤ n)
    (hp : p ≤ n) (hH : H ≤ n) :
    (n^4 + (M^2+1)*(6*p+3*M^2+6+2*d)) +
      ((M^2+1)*(32*n^3)+2*H^2) +
      3*(M^2+1) + (M^2+1)*(32*n^3+6*(M^2+1)) + 2*d*(M^2+1) ≤ d*n^8 := by
  let c := M^2+1
  have hn : 1 ≤ n := by omega
  have hn2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hn3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have hn4 : n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have hcap : c ≤ 2*n := by unfold c; omega
  have hR : 6*p+3*M^2+6+2*d ≤ 17*d*n := by
    have h1 := Nat.le_mul_of_pos_left n hd
    have h2 := Nat.le_mul_of_pos_right d hn
    have h3 : 1 ≤ d*n := hn.trans h1
    rw [Nat.mul_assoc]
    omega
  have ha : c*(6*p+3*M^2+6+2*d) ≤ 34*d*n^2 :=
    (Nat.mul_le_mul hcap hR).trans_eq (by ring)
  rw [Nat.mul_assoc] at ha
  have hb : c*(32*n^3) ≤ 64*n^4 :=
    (Nat.mul_le_mul_right _ hcap).trans_eq (by ring)
  have hc : 2*H^2 ≤ 2*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
  have hF : 32*n^3+6*c ≤ 44*n^3 := by omega
  have he : c*(32*n^3+6*c) ≤ 88*n^4 :=
    (Nat.mul_le_mul hcap hF).trans_eq (by ring)
  have hh : 2*d*c ≤ 4*d*n :=
    (Nat.mul_le_mul_left _ hcap).trans_eq (by ring)
  rw [show 4*d*n = 4*(d*n) by ring] at hh
  have hbase : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have hz : n^4 ≤ d*n^4 := Nat.le_mul_of_pos_left _ hd
  have hz2 : d*n^2 ≤ d*n^4 := Nat.mul_le_mul_left _ (hn3.trans hn4)
  have hz1 : d*n ≤ d*n^4 := Nat.mul_le_mul_left _ (hn2.trans (hn3.trans hn4))
  have hdn : d*n^4 ≤ d*n^7 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))
  have hd8 : 256*(d*n^7) ≤ d*n^8 := calc
    _ = (d*n^7)*256 := Nat.mul_comm _ _
    _ ≤ (d*n^7)*n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  change (n^4+c*(6*p+3*M^2+6+2*d))+(c*(32*n^3)+2*H^2)+
    3*c+c*(32*n^3+6*c)+2*d*c ≤ _
  omega

private theorem depthAux {A K s : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) :
    4 ≤ s*A ∧ (n A K) = ((2^(s*A))^4:ℕ) ∧ K/2-1 ≤ n A K := by
  have hp : 4 ≤ s*A := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hn : n A K = ((2^(s*A))^4:ℕ) := by
    change (M₀ A K)^4 = _
    rw [M₀_dyadic hdy]
  have hk : K ≤ n A K := (Nat.le_self_pow (by omega : A ≠ 0) K).trans (Nat.le_self_pow (by decide) _)
  exact ⟨hp,hn,(show K/2-1 ≤ K by omega).trans hk⟩

private theorem traversalSetupAux {p d k : ℕ} (hp : 4 ≤ p) (hd : 1 ≤ d)
    (hk : k ≤ ((2^p)^4:ℕ)) (X Z : Vec d) :
    let M := (2^p:ℕ)
    let m := M^4
    let c := M^2+1
    (rootSetupRun p X Z).tape.length + (varianceRun p k).tape.length +
      3*c+c*(32*m^3+6*c)+2*d*c ≤ d*m^8 := by
  dsimp only
  obtain ⟨hm,hm2,hp', _, _⟩ := sizeAux hp
  have hv := varianceRun_count_le p k
  have hv' := Nat.mul_le_mul_left (((2^p)^2:ℕ)+1) (ruleAux hp (le_refl ((2^p)^2)))
  have h := setupAux hd hm hm2 hp' hk
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (rootSetupRun_count_le p hp X Z)
      (hv.trans (Nat.add_le_add_right hv' _))) _) _) _).trans h


private theorem cacheRootVisitCount {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (hp : 1 ≤ s*A)
    (gradient : Vec d → Vec d) (entries : Cache (s*A) d) (fresh : Noise (s*A) d)
    (X Z : Vec d) (i : Clock (s*A)) :
    (cacheVisitRun (q A K) (bits A K s) (readCell (varianceRun (s*A) (K/2-1)).value)
      gradient entries fresh (K/2-1) (rootReadRun (rootSetupRun (s*A) X Z).value .physical i).value).tape.length ≤
      (d*n A K^7+(1+entries.length*(10*(K/2)+1)))*VisitCost.fan (2^(s*A)) (K/2)^(K/2-1) := by
  rw [rootSetupRun_exact _ hp, rootReadRun_exact]
  apply cacheVisitRun_live_count hA hK hdy hcut hd _ gradient entries fresh (K/2-1) 0
  · rw [packedRoot_abstract]
    exact .root .physical X Z i
  · exact packedRoot_sized _ _ _ _
  · omega
  · rfl
  · exact fun _ hi => varianceRun_exact hp hi

private theorem cacheRootCallRun_count {p d : ℕ} (q L : ℝ) (k : ℕ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (entries : Cache p d) (fresh : Noise p d) (block : PackedTable p d)
    (i : Clock p) (T : ℕ)
    (h : (cacheVisitRun q L variance gradient entries fresh k (rootReadRun block .physical i).value).tape.length ≤ T) :
    (cacheRootCallRun q L k variance gradient entries fresh block i).tape.length ≤
      (6*p+gridN p*(6*gridN p*i.val+7)+i.val+8)+6*block.length+T := by
  have hw := fejerRun_cost_le (2*p) (gridN p) i
  have hr := rootReadRun_count block .physical i
  simp only [cacheRootCallRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append]
  omega

theorem cachePhysicalRun_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (X Z : Vec d) (gradient : Vec d → Vec d)
    (entries : Cache (s*A) d) (fresh : Noise (s*A) d)
    (he : entries.length ≤ (physicalWeights (s*A) (K/2)).length) :
    (cachePhysicalRun (q A K) (bits A K s) (K/2-1) X Z gradient entries fresh).tape.length ≤ d*n A K^K := by
  obtain ⟨hp,hn,hk⟩ := depthAux hA hK hdy
  have hp' : 1 ≤ s*A := by omega
  let p := s*A
  let k := K/2-1
  let M := (2^p:ℕ)
  let m := n A K
  let c := M^2+1
  let f := VisitCost.fan M (K/2)
  let W := 32*m^3
  let b := d*m^7+(1+entries.length*(10*(K/2)+1))
  let T := b*f^k
  let block : Exec (PackedTable p d) := rootSetupRun p X Z
  let var := varianceRun p k
  let ix := rootIndicesRun p
  let call := cacheRootCallRun (q A K) (bits A K s) k (readCell var.value) gradient entries fresh block.value
  let children := mapRun call ix.value
  have hroots : ix.value.length ≤ c := by
    rw [rootIndicesRun_exact]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hblock : block.value.length ≤ c := by
    rw [rootSetupRun_exact p hp']
    simp [rootBlock, c, M]
  have ht (i : Clock p) : (call i).tape.length ≤ W+6*c+T := by
    have hT := cacheRootVisitCount hA hK hdy hcut hd hp' gradient entries fresh X Z i
    apply (cacheRootCallRun_count _ _ _ _ _ _ _ _ _ T hT).trans
    have hR := ruleAux hp (Nat.le_of_lt_succ i.isLt)
    have hW : 6*p+gridN p*(6*gridN p*i.val+7)+i.val+8 ≤ W := by
      unfold W m
      rw [hn]
      change 6*p+gridN p*(6*gridN p*i.val+7)+i.val+8 ≤ 32*(((2^p)^4:ℕ)^3)
      exact (Nat.add_le_add_left (show 8 ≤ 11 by decide) _).trans hR
    exact Nat.add_le_add_right (Nat.add_le_add hW (Nat.mul_le_mul_left 6 hblock)) _
  have hc : children.tape.length ≤ c*(W+6*c+T) :=
    (mapRun_cost_le call ix.value _ (fun i _ => ht i)).trans (Nat.mul_le_mul_right _ hroots)
  have hadd : (accumulateRun children.value).tape.length ≤ 2*d*c := by
    apply (accumulateRun_cost_le _).trans
    rw [show children.value = ix.value.map (fun i => (call i).value) from mapRun_exact _ _,
      List.length_map]
    exact Nat.mul_le_mul_left _ hroots
  have hi : ix.tape.length ≤ 3*c := rootIndicesRun_count p
  have hcF : c ≤ f := by
    unfold f c VisitCost.fan
    omega
  have hK' : k+1 = K/2 := Nat.sub_add_cancel (by omega)
  have hVisit : c*T ≤ b*f^(K/2) := calc
    _ ≤ f*T := Nat.mul_le_mul_right _ hcF
    _ = b*f^(k+1) := by unfold T; ring
    _ = _ := by rw [hK']
  have hpre : block.tape.length+var.tape.length+3*c+c*(W+6*c)+2*d*c ≤ d*m^8 := by
    unfold W m
    rw [hn]
    exact traversalSetupAux hp hd (hn ▸ hk) X Z
  simp only [cachePhysicalRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append]
  change block.tape.length+(var.tape.length+(ix.tape.length+
    (children.tape.length+(accumulateRun children.value).tape.length))) ≤ _
  apply (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add hi (Nat.add_le_add hc hadd)) _) _).trans
  calc
    _ = (block.tape.length+var.tape.length+3*c+c*(W+6*c)+2*d*c)+c*T := by ring
    _ ≤ d*m^8+b*f^(K/2) := Nat.add_le_add hpre hVisit
    _ ≤ _ := cachedTraversalBudget hA hK hdy hcut hd _ he


end
end ColdStartV13.VisitCachedTraversalBudget
