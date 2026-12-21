import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBRootStarTable
import ColdStartV13.HeatFlowVelocity

/-! Exact real Hessian from the native fitted old chart equals the bilinear form
in the source table. This only changes representation, not the law or the radius. -/
namespace ColdStartV13.V0808DirectLiteralHeatForm
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.HeatFlowVelocity (heatPotential heatPotential_eq_smoothed)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialHEBRootStarTable (V)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x z w : X) :
    inner ℝ (fderiv ℝ (gradient (heatPotential (gibbs (scaledPotential C.U C.a)) (1-t^2))) x z) w=
      fderiv ℝ (fderiv ℝ (V C t)) x z w := by
  let P := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hδ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let F := V C t
  have hF : ContDiff ℝ 2 F := smoothedPotential_contDiff P (Real.sqrt_pos.mpr hδ)
  have he : heatPotential P (1-t^2)=F := heatPotential_eq_smoothed _ hδ
  let R : StrongDual ℝ X→L[ℝ]X := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : fderiv ℝ (gradient F) x=R.comp (fderiv ℝ (fderiv ℝ F) x) :=
    (R.hasFDerivAt.comp x ((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv
  change inner ℝ (fderiv ℝ (gradient (heatPotential P (1-t^2))) x z) w=
    fderiv ℝ (fderiv ℝ F) x z w
  rw [he,hD,ContinuousLinearMap.comp_apply]
  exact toDual_symm_apply

end
end ColdStartV13.V0808DirectLiteralHeatForm
#assert_standard_axioms ColdStartV13.V0808DirectLiteralHeatForm.actual
#print axioms ColdStartV13.V0808DirectLiteralHeatForm.actual
