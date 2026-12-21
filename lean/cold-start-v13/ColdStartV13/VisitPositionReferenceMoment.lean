import ColdStartV13.HeatNoiseScore
import ColdStartV13.GainFieldLipschitz
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace ColdStartV13.VisitPositionReferenceMoment
open MeasureTheory ProbabilityTheory ColdStartV13.HeatNoiseScore
open scoped NNReal
open InnerProductSpace ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.SmoothGibbsCurvature
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
noncomputable section

/-- An entering first position moment suffices for the fixed smooth reference
score after the actual independent Gaussian position refresh. -/
theorem heat_reference_score_integrable {A E : Type*}
    [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (A×E)) [IsProbabilityMeasure μ] (v : ℝ)
    (hX : Integrable (Prod.snd : A×E → E) μ)
    {s : E → E} {L : ℝ≥0} (hL : LipschitzWith L s) :
    Integrable (fun z : (A×E)×E => s (heatObservation v (z.1.2,z.2)))
      (μ.prod (stdGaussian E)) := by
  let γ := stdGaussian E
  let X := fun z : (A×E)×E => heatObservation v (z.1.2,z.2)
  have hG : Integrable (id : E → E) γ := IsGaussian.integrable_id
  have hXi : Integrable X (μ.prod γ) :=
    (hX.comp_fst γ).add ((hG.comp_snd μ).smul (Real.sqrt v))
  have hXm : Measurable X := by unfold X heatObservation; fun_prop
  have hm : AEStronglyMeasurable (fun z => s (X z)) (μ.prod γ) :=
    (hL.continuous.stronglyMeasurable.comp_measurable hXm).aestronglyMeasurable
  refine ((hXi.norm.const_mul (L:ℝ)).add (integrable_const ‖s 0‖)).mono' hm (.of_forall fun z => ?_)
  calc
    ‖s (X z)‖ = ‖(s (X z)-s 0)+s 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖s (X z)-s 0‖ + ‖s 0‖ := norm_add_le _ _
    _ ≤ (L:ℝ)*‖X z‖ + ‖s 0‖ := add_le_add (by
      simpa only [dist_eq_norm, sub_zero] using hL.dist_le_mul (X z) 0) (le_refl _)

/-- The actual radius-one target reference π₁ has a Lipschitz log score
and its mark is integrable on the actual refreshed source, with no
additional envelope hypothesis. -/
theorem actual_reference_score_integrable {B E : Type*}
    [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (B×E)) [IsProbabilityMeasure μ] (v : ℝ)
    (hX : Integrable (Prod.snd : B×E → E) μ)
    {U : E→ℝ} {κ a : ℝ} (hκ : 1 ≤ κ) (ha : 0 < a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hMode : ∀ x, U x₀ ≤ U x) :
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    let π := gibbs (scaledPotential U a)
    let s := -(gradient (smoothedPotential π 1))
    LipschitzWith (⟨a,ha.le⟩:ℝ≥0) s ∧
    Integrable (fun z : (B×E)×E => s (heatObservation v (z.1.2,z.2)))
      (μ.prod (stdGaussian E)) := by
  intro π s
  obtain ⟨hProb,hH,_⟩ := v13_normalized_posterior_curvature hκ ha zero_lt_one le_rfl hsc
    (hU.differentiable one_ne_zero) hLip x₀ hMode
  let : IsProbabilityMeasure π := hProb
  have hP := smoothedPotential_contDiff π zero_lt_one
  have hR := (gradient_lipschitz_of_bounds hP (show 0 ≤ a/(κ+a) by positivity) ha.le hH).neg
  exact ⟨hR,heat_reference_score_integrable μ v hX hR⟩

end
end ColdStartV13.VisitPositionReferenceMoment
