import ColdStartV13.VisitTerminalTwoProjectionGeometry
import ColdStartV13.GibbsLowerCurvatureLogSobolev

namespace ColdStartV13.VisitTerminalDiscardedReferenceLSI
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsLikelihoodLogSobolev
open ColdStartV13.GibbsLowerCurvatureLogSobolev ColdStartV13.VisitTerminalTwoProjectionGeometry
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp conditional Fisher price for the discarded N under the
physical position shear. No upper-curvature premise is imposed and
the coefficient is the same Gaussian half as for the first discarded
orthogonal frame. -/
theorem shear_fisher {V ell : E→ℝ} (hV : Continuous V) (hC : ConvexOn ℝ univ V)
    (c : ℝ) (x : E) (hell : ContDiff ℝ 1 ell)
    (hi : Integrable (fun y=>Real.exp (ell y)) (gibbs (fun n=>V (x-c • n)+(1/2)*‖n‖^2))) :
    let q := gibbs (fun n=>V (x-c • n)+(1/2)*‖n‖^2)
    klDiv (q.tilted ell) q ≤ ENNReal.ofReal (1/2)*likelihoodFisher q ell := by
  intro q
  have W : Continuous (fun n=>V (x-c • n)+(1/2)*‖n‖^2) :=
    (hV.comp (continuous_const.sub (continuous_id.const_smul _))).add
      (continuous_const.mul (continuous_norm.pow 2))
  have h := gibbs_kl_tilted_lowerOnly (show 0<(1:ℝ) by norm_num) W
    (discarded_reference_curvature hC c x) hell hi
  norm_num at h
  exact h

#print axioms shear_fisher
end
end ColdStartV13.VisitTerminalDiscardedReferenceLSI
