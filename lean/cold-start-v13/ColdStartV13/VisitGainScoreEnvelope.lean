import ColdStartV13.VisitComplementDensity
namespace ColdStartV13.VisitGainScoreEnvelope
open ColdStartV13.VisitComplementDensity
open scoped InnerProductSpace
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem logGrad_le {f : X→ℝ} (hf : Differentiable ℝ f) (hp : ∀ x, 0 < f x) {x : X} {B : ℝ}
    (hb : ‖fderiv ℝ f x‖ ≤ B * f x) :
    ‖fderiv ℝ (fun y => Real.log (f y)) x‖ ≤ B := by
  rw [((hf x).hasFDerivAt.log (hp x).ne').fderiv,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp x).le)]
  calc
    (f x)⁻¹ * ‖fderiv ℝ f x‖ ≤ (f x)⁻¹ * (B*f x) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hp x).le)
    _ = B := by field_simp [(hp x).ne']

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem retained_relative_score_bound (f : X→ℝ) (hf : ContDiff ℝ 2 f) (hp : ∀ x, 0 < f x)
    (C : ℝ) (hc : ∀ x, ‖fderiv ℝ f x‖ ≤ C*(1+‖x‖)*f x) (x : X) :
    ‖fderiv ℝ (fun y => Real.log (f y/stdDensity y)) x‖ ≤ (C+1)*(1+‖x‖) := by
  have ha := logGrad_le (hf.differentiable (by norm_num)) hp (hc x)
  have hb := logGrad_le (stdDensity_contDiff.differentiable (by norm_num)) stdDensity_pos (stdDensity_gradient_ratio x)
  have he : (fun y => Real.log (f y/stdDensity y)) =
      (fun y => Real.log (f y) - Real.log (stdDensity y)) :=
    funext (fun y => Real.log_div (hp y).ne' (stdDensity_pos y).ne')
  let A := fun y => Real.log (f y)
  let B := fun y : X => Real.log (stdDensity y)
  have hdA : DifferentiableAt ℝ A x := (hf.differentiable (by norm_num) x).log (hp x).ne'
  have hdB : DifferentiableAt ℝ B x := (stdDensity_contDiff.differentiable (by norm_num) x).log (stdDensity_pos x).ne'
  rw [he]
  change ‖fderiv ℝ (A-B) x‖ ≤ _
  rw [(hdA.hasFDerivAt.sub hdB.hasFDerivAt).fderiv]
  calc
    ‖fderiv ℝ A x - fderiv ℝ B x‖ ≤ ‖fderiv ℝ A x‖ + ‖fderiv ℝ B x‖ := norm_sub_le _ _
    _ ≤ C*(1+‖x‖)+‖x‖ := add_le_add ha hb
    _ ≤ (C+1)*(1+‖x‖) := by linarith
end
end ColdStartV13.VisitGainScoreEnvelope
#print axioms ColdStartV13.VisitGainScoreEnvelope.retained_relative_score_bound