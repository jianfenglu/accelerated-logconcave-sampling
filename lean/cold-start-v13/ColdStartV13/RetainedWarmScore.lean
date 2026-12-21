import ColdStartV13.RetainedWarmLikelihood
import Mathlib.MeasureTheory.Function.L2Space

/-! The physical warm fibre's absolute score is square integrable for the
actual retained Gaussian observation, without an a priori Fisher input
on the unobserved momentum. -/
namespace ColdStartV13.RetainedWarmScore
open MeasureTheory Filter ProbabilityTheory
open ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.HeatTail ColdStartV13.HeatEquation
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
theorem ell_derivative_growth (μ : Measure E) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) :
    ∃ K : ℝ, 0<K ∧ ∀ y, ‖fderiv ℝ (ell μ β) y‖ ≤ K*(1+‖y‖) := by
  let ν := scaledPrior μ β
  let v := 1-β^2
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (fun p : E => β • p) μ from by fun_prop)).2
      inferInstance
  have hv : 0<v := sub_pos.mpr hβ
  obtain ⟨C,hC,hC'⟩ := spatial_window_bounds ν hv le_rfl
  refine ⟨C+1,by positivity,?_⟩
  intro y
  let P := potential ν v
  have hP : DifferentiableAt ℝ P y := by
    change DifferentiableAt ℝ (fun x => -Real.log (density ν v x)) y
    obtain ⟨hD,hP⟩ := gaussian_density_contDiff_pos ν hv
    exact ((hD.log (fun z => (hP z).ne')).neg.differentiable (by norm_num)) y
  have hQ (x : E) : HasFDerivAt (fun y : E => ‖y‖^2/2) (innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).norm_sq.const_mul (1/2:ℝ)
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      change ‖y‖^2/2 = (1/2:ℝ)*‖y‖^2
      ring)
    refine h'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,id_eq,smul_apply,smul_eq_mul]
    ring
  have hd : fderiv ℝ (ell μ β) y = -fderiv ℝ P y+innerSL ℝ y := by
    have h := ((hP.hasFDerivAt.neg).sub_const (Real.log (prefactor E 1))).add (hQ y)
    have he (x : E) : ell μ β x = (-P x-Real.log (prefactor E 1))+‖x‖^2/2 := by
      unfold ell P potential ν v
      ring
    exact (h.congr_of_eventuallyEq (Eventually.of_forall he)).fderiv
  rw [hd]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  have hpot := (hC' v ⟨le_rfl,le_rfl⟩ y u hu).1
  have hinner := norm_inner_le_norm (𝕜:=ℝ) y u
  rw [hu,mul_one] at hinner
  change |(-fderiv ℝ P y u)+inner ℝ y u| ≤ _
  have h₁ := abs_add_le (-fderiv ℝ P y u) (inner ℝ y u)
  rw [abs_neg] at h₁
  refine h₁.trans ?_
  change |inner ℝ y u|≤‖y‖ at hinner
  unfold growth1 at hpot
  nlinarith only [hpot,hinner]


end
end ColdStartV13.RetainedWarmScore
