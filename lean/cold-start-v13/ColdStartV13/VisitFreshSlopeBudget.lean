import ColdStartV13.ClockJacobi
import Mathlib.Analysis.SpecificLimits.Normed
namespace ColdStartV13.VisitFreshSlopeBudget
open Set
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] in
private theorem unit_det_ne {T : E→L[ℝ]E} (h : IsUnit T) : T.det ≠ 0 := by
  obtain ⟨u,rfl⟩ := h
  have he : ((u : E→L[ℝ]E) * (↑u⁻¹ : E→L[ℝ]E)).toLinearMap = LinearMap.id := by
    rw [Units.mul_inv]; rfl
  change LinearMap.det (u : E→L[ℝ]E).toLinearMap ≠ 0
  intro hz
  have h := congrArg LinearMap.det he
  change LinearMap.det (((u : E→L[ℝ]E).toLinearMap).comp (↑u⁻¹ : E→L[ℝ]E).toLinearMap) =
    LinearMap.det (LinearMap.id : E→ₗ[ℝ]E) at h
  rw [LinearMap.det_comp,hz,zero_mul,LinearMap.det_id] at h
  exact zero_ne_one h

theorem det_and_inverse {T : E→L[ℝ]E} (h : ‖T-1‖ ≤ 1/2) : 0<T.det ∧ ‖Ring.inverse T‖ ≤ 2 := by
  let B := 1-T
  let M := fun t : ℝ => 1-t • B
  have hn : ‖B‖≤1/2 := by simpa only [B,norm_sub_rev] using h
  have hu (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : IsUnit (M t) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hn (norm_nonneg _) zero_le_one).trans_lt (by norm_num)
  have hM₀ : M 0 = 1 := by simp [M]
  have hM₁ : M 1 = T := by simp [M,B]
  have hT : IsUnit T := hM₁ ▸ hu 1 (by simp)
  constructor
  · by_contra! hneg
    have hc : Continuous (fun t => (M t).det) := ContinuousLinearMap.continuous_det.comp
      (continuous_const.sub (continuous_id.smul continuous_const))
    have hz : 0∈Icc ((M 1).det) ((M 0).det) := by
      rw [hM₁,hM₀]; refine ⟨hneg,?_⟩
      change 0 ≤ LinearMap.det (LinearMap.id : E→ₗ[ℝ]E)
      rw [LinearMap.det_id];exact zero_le_one
    obtain ⟨u,hu',hz'⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hz
    exact unit_det_ne (hu u hu') hz'
  · have he : Ring.inverse T = 1+B*Ring.inverse T := by rw [show B=(1: E→L[ℝ]E)-T by rfl,sub_mul,one_mul,Ring.mul_inverse_cancel T hT]; abel
    have hi : ‖(1:E→L[ℝ]E)‖≤1 := ContinuousLinearMap.norm_id_le
    have hineq := (norm_add_le (1:E→L[ℝ]E) (B*Ring.inverse T)).trans
       (add_le_add hi ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))
    rw [←he] at hineq
    linarith

omit [FiniteDimensional ℝ E] in
theorem actual_slope_budget (ψ : E×E→E) (hψ : Differentiable ℝ ψ)
    (hp : ∀ x z x' z', ‖(ψ (x,z)-z)-(ψ (x',z')-z')‖ ≤ 1*(‖x-x'‖+(1/2)*‖z-z'‖))
    (x z : E) :
    ‖fderiv ℝ (fun u => ψ (x,u)) z - 1‖ ≤ 1/2 ∧ ‖fderiv ℝ ψ (x,z)‖≤3 := by
  constructor
  · have h₀ : LipschitzWith (1/2 : NNReal) (fun v => ψ (x,v)-v) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [dist_eq_norm,dist_eq_norm]
      have h := hp x u x v
      simpa using h
    have hd : DifferentiableAt ℝ (fun v => ψ (x,v)) z := (hψ _).comp z
      ((differentiableAt_const (c:=x)).prodMk differentiableAt_id)
    have hl := norm_fderiv_le_of_lipschitz ℝ (x₀:=z) h₀
    change ‖fderiv ℝ ((fun v => ψ (x,v)) - id) z‖ ≤ _ at hl
    rw [(hd.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv] at hl
    change ‖fderiv ℝ (fun u => ψ (x,u)) z - ContinuousLinearMap.id ℝ E‖ ≤ 1/2
    simpa using hl
  · apply norm_fderiv_le_of_lipschitz ℝ (C:=3)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    have H := hp u.1 u.2 v.1 v.2
    have hh : ψ u-ψ v = ((ψ u-u.2)-(ψ v-v.2))+(u.2-v.2) := by abel
    rw [hh]
    have hx : ‖u.1-v.1‖ ≤ ‖u-v‖ := norm_fst_le (u-v)
    have hz : ‖u.2-v.2‖ ≤ ‖u-v‖ := norm_snd_le (u-v)
    refine (norm_add_le ..).trans ?_
    norm_num only [NNReal.coe_ofNat]
    change ‖ψ u-u.2-(ψ v-v.2)‖ ≤ 1*(‖u.1-v.1‖+1/2*‖u.2-v.2‖) at H
    linarith [norm_nonneg (u-v)]
#print axioms det_and_inverse
#print axioms actual_slope_budget
end
end ColdStartV13.VisitFreshSlopeBudget