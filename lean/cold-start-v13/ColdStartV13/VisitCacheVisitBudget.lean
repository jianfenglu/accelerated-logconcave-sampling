import ColdStartV13.VisitCacheController

/-!
# Counting cache-backed recursive visits on the manuscript's Live states

The existing local arithmetic estimate is reused; the extra charge is the
finite projection-cache lookup, bounded using the actual path length.
-/

namespace ColdStartV13.VisitCacheVisitBudget

open Finset VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic
open VisitChargedController VisitTableArithmetic VisitLocalKernel VisitDenseArithmetic
open VisitRuleArithmetic VisitGrid VisitScales VisitStorageBridge VisitScheduledKernel Precision
open VisitChargeBounds VisitProjectionCache VisitCacheController

noncomputable section

private theorem referPathLen {p d : ℕ} {cfg c : PackedConfig p d} {a : Addr p}
    (h : (packedReferRun cfg a).value = some c) : c.path.length = cfg.path.length+1 := by
  simp only [packedReferRun, Exec.thenDo, Exec.pure] at h
  cases hh : (scopeGetRun cfg.scope a).value with
  | none => simp [hh] at h
  | some row =>
    simp only [hh, Option.map_some, Option.some.injEq] at h
    subst c
    rfl

theorem cacheVisitRun_live_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (cache : Cache (s*A) d) (fresh : Noise (s*A) d)
    (fuel depth : ℕ) (cfg : PackedConfig (s*A) d)
    (h : Live A K s d depth cfg.abstract) (hS : Sized cfg (blockSize (s*A)))
    (hdepth : fuel+depth+1 = K/2) (hpath : cfg.path.length = depth+1)
    (hvar : ∀ k < fuel, variance k = ForceTree.noiseVariance (outputWeight (s*A)) k) :
    (cacheVisitRun (q A K) (bits A K s) variance gradient cache fresh fuel cfg).tape.length ≤
      (d*n A K^7+(1+cache.length*(10*(K/2)+1)))*(VisitCost.fan (2^(s*A)) (K/2))^fuel := by
  let p := s*A
  let M := (2^p:ℕ)
  let n₀ := n A K
  let q₀ := q A K
  let L : ℝ := bits A K s
  let H := K/2
  let B := blockSize p
  let f := VisitCost.fan M H
  let noise := cacheNoise cache fresh
  let extra := 1+cache.length*(10*H+1)
  let b := d*n₀^7+extra
  have P := VisitCoefficients.fixed_parameters hA hK hdy hcut
  have hA' : 18 ≤ A := by omega
  have hA1 : 1 ≤ A := by omega
  have hp : 1 ≤ p := P.p_pos
  have hm0 : M₀ A K = M := M₀_dyadic hdy
  have hnEq : n₀ = M^4 := by dsimp [n₀,n]; rw [hm0]
  have hm16 : 16 ≤ M := (show 16 ≤ K from hK).trans
    ((Nat.le_self_pow (by omega : A ≠ 0) K).trans_eq hm0)
  have hn16 : 4096 ≤ n₀ := by
    rw [hnEq]
    exact (show 4096 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left hm16 4)
  have hn1 : 1 ≤ n₀ := by omega
  have hm0' : 1 ≤ M := by omega
  have hb1 : 1 ≤ b := by unfold b extra; omega
  have hkM : K ≤ n₀ := (Nat.le_self_pow (by omega : A ≠ 0) K).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hm1 : M+1 ≤ 2*M := by omega
  have hm2 : M^2+1 ≤ 2*M^2 := by
    have xx : 0 < M^2 := Nat.pow_pos (by omega)
    omega
  have hBn : B ≤ 8*n₀ := by
    rw [hnEq]
    change (M^2+1)*(M+1)*(M+1) ≤ _
    exact (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm1) hm1).trans_eq (by ring)
  have hOutCap : M^2+1 ≤ 2*n₀ := by
    rw [hnEq]
    exact hm2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm0' (by decide)))
  induction fuel generalizing depth cfg with
  | zero =>
    by_cases hh : cfg.task = .decode <;>
      simpa only [cacheVisitRun, visitRun, taskEqRun, Exec.thenDo, hh, Exec.pure,
        decide_eq_true_eq, ite_true, ite_false, List.append_nil, List.length_cons, List.length_nil, pow_zero, mul_one]
        using hb1
  | succ k ih =>
    have hdp : depth+1 < K/2 := by omega
    have hFuel : k = K/2-(depth+2) := by omega
    have hvarK := hvar k (Nat.lt_succ_self _)
    have hvar' (i : ℕ) (hi : i < k) := hvar i (by omega)
    let cont := cacheVisitRun q₀ L variance gradient cache fresh k
    let ctl := visit q₀ L gradient noise k
    let T := b*f^k
    let look := 2*cfg.scope.length+6*B
    have he (x : PackedConfig p d) : (cont x).value = ctl x.abstract :=
      cacheVisitRun_exact hp q₀ L variance gradient cache fresh k hvar' x
    have hgSize : cfg.scope.length ≤ H := by
      have hlen := live_scope_bound h P hA'
      simp only [PackedConfig.abstract, PackedScope.abstract, List.length_map] at hlen
      exact hlen.trans hdp.le
    have hgSizeN : cfg.scope.length ≤ n₀ := hgSize.trans (by dsimp [H]; omega)
    have hg := (h.ready P hA').good
    have hrCap : cfg.row.refs.length ≤ 8*n₀^2 := by
      have hsize : cfg.abstract.scope.length ≤ n₀ := by
        simpa [PackedConfig.abstract, PackedScope.abstract] using hgSizeN
      exact (hg.1.2.trans (Nat.mul_le_mul hsize hBn)).trans_eq (by ring)
    have hARefs := activeRefs_bound cfg.abstract hg
    have hRef (a : Addr p × ℝ) (c : PackedConfig p d) (_ : a ∈ activeRefs cfg.row)
        (hcall : (packedReferRun cfg a.1).value = some c) : (cont c).tape.length ≤ T := by
      have hRefTok := packedReferRun_abstract cfg a.1
      rw [hcall, Option.map_some] at hRefTok
      have hc := h.reference a.1 hRefTok.symm hdp
      exact ih (depth+1) c hc (packedRefer_sized hS hcall) (by omega)
        (by rw [referPathLen hcall, hpath]) hvar'
    let refs := (activeRefs cfg.row).map fun a => (callRef cont cfg a).value
    let G := readGain noise cfg.abstract
    let N := noise cfg.path .shift
    let pre := packedPrepareRun q₀ L (variance k) cfg refs N G
    let tab := gridBlock pre.value.2
    have hrefEq : refs = runningRefs q₀ L gradient noise k cfg.abstract := by
      unfold refs runningRefs
      simp only [callRef_abstract cont ctl he]
      rfl
    have hprepAbstract : (prepareRun q₀ L (variance k) cfg.abstract refs N G).tape.length ≤ d*n₀^6 := by
      have hh := actualPrepare_cost h hA hK hdy hcut hd hdp gradient noise
      unfold actualPrepare at hh
      rw [← hFuel] at hh
      rw [hrefEq, hvarK]
      exact hh
    have hPre : pre.tape.length ≤ d*n₀^6 + cfg.row.refs.length*look :=
      (packedPrepareRun_count q₀ L (variance k) cfg refs N G B hS).trans
        (Nat.add_le_add_right hprepAbstract _)
    have hOut (i : Clock p) : (cont (packedOutputRun cfg tab i).value).tape.length ≤ T := by
      let rr := (packedOutputRun cfg tab i).value
      let S := accumulate refs +
        (cfg.row.radius * √((VisitShift.endpoint (R q₀ (cfg.row.radius*cfg.row.speed)))^2 -
          variance k * shiftNorm cfg.abstract.scope cfg.row^2)) • N
      let table := gridRows q₀ L cfg.abstract S G
      have hw : tab = gridBlock ((allCube p).map table) := by
        unfold tab pre table S
        rw [packedPrepareRun_exact, prepareRun_exact]
        rfl
      have hr : rr.abstract = outputCfg cfg.abstract table i := by
        dsimp only [rr]
        rw [hw, packedOutputRun_abstract]
      exact ih (depth+1) rr (hr ▸ h.output S G i hdp)
        (packedOutput_sized hS (gridBlock_length_le _) i) (by omega)
        (by change (cfg.path.length+1) = (depth+1)+1; rw [hpath]) hvar'
    have hCount := chargedStep_count q₀ L (variance k) noise cont cfg hS hRef hPre hOut
    rw [cacheVisitRun, cacheStep_base]
    change (([VisitCost.ScalarOp.compare] ++
      (if cfg.task = .auxiliary then [] else (cacheReadRun cfg.path cache).tape)) ++
      (chargedStep q₀ L (variance k) noise cont cfg).tape).length ≤ b*f^(k+1)
    rw [List.length_append]
    have hext : ([VisitCost.ScalarOp.compare] ++
      (if cfg.task = .auxiliary then [] else (cacheReadRun cfg.path cache).tape)).length ≤ extra := by
      have hh := (cacheReadRun_count cfg.path cache).trans
        (Nat.mul_le_mul_left _ (show 10*cfg.path.length+1 ≤ 10*H+1 by rw [hpath]; dsimp [H]; omega))
      rw [List.length_append]
      by_cases ht : cfg.task = .auxiliary <;> simp only [ht, ite_true, ite_false, List.length_cons, List.length_nil]
      · unfold extra; omega
      · exact Nat.add_le_add_left hh 1
    apply (Nat.add_le_add hext hCount).trans
    let u := (activeRefs cfg.row).length
    let o := numOutputs cfg
    have ho : o ≤ M^2+1 := numOutputs_le cfg
    have hu : u ≤ cfg.row.refs.length := by
      dsimp only [u, activeRefs]
      exact List.length_filter_le _ _
    have hbnd := arithmetic_budget hd hn16 hrCap hu hBn hgSizeN hOutCap ho
    have hsum : 1+u+o ≤ f := by
      have hh : u ≤ H*B := hARefs.trans (Nat.mul_le_mul_right _
        (by simpa [PackedConfig.abstract, PackedScope.abstract] using hgSize))
      have hf : f = 1+H*B+(M^2+1) := by unfold f B VisitCost.fan blockSize M p; ring
      rw [hf, add_assoc 1 u o, add_assoc 1 (H*B) (M^2+1)]
      exact Nat.add_le_add_left (Nat.add_le_add hh ho) _
    have hT : b ≤ T := by
      have hf : 0 < f := by unfold f VisitCost.fan; omega
      simpa [T] using Nat.mul_le_mul_left b (Nat.pow_pos (n:=k) hf)
    have hbnd' : d*n₀^6+(cfg.row.refs.length+u)*look+o*(16*n₀^3+6*B)+
        (cfg.row.refs.length+2*d*(M^2+1)+4*d+4) ≤ d*n₀^7 := hbnd
    calc
      _ = extra+(d*n₀^6+(cfg.row.refs.length+u)*look+o*(16*n₀^3+6*B)+
            (cfg.row.refs.length+2*d*(M^2+1)+4*d+4)) + (u+o)*T := by
        rw [hnEq]
        unfold u o look B p M
        ring
      _ ≤ b+(u+o)*T := (Nat.add_le_add_right (Nat.add_le_add_left hbnd' _) _).trans_eq (by unfold b; ring)
      _ ≤ (1+u+o)*T := (Nat.add_le_add_right hT _).trans_eq (by ring)
      _ ≤ f*T := Nat.mul_le_mul_right _ hsum
      _ = _ := by unfold T; ring

end
end ColdStartV13.VisitCacheVisitBudget
