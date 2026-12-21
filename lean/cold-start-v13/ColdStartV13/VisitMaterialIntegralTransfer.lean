import ColdStartV13.VisitEulerianDensityPair
namespace ColdStartV13.VisitMaterialIntegralTransfer
open MeasureTheory Filter Set
open scoped Topology
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitEulerianFluxCancellation
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 480000
/-- The fixed-chart Jacobian cancels when identifying the raw weighted
derivative with the Eulerian material derivative minus convection. -/
theorem rate (C : E≃E) (p : ℝ×E→ℝ) (raw : ℝ→E→ℝ) (T : ℝ×E→ℝ)
    (W : E→E) (M G : E→ℝ) (t : ℝ) (x : E) (j : ℝ) (hj : j≠0)
    (hraw : raw t x≠0) (hchart : ∀ s,p (s,C x)=j*raw s x)
    (hG : HasDerivAt (fun s=>raw s x*T (s,C x)) (raw t x*G x) t)
    (hP : DifferentiableAt ℝ p (t,C x)) (hT : DifferentiableAt ℝ T (t,C x)) (hpos : 0<p (t,C x))
    (hPDE : HasDerivAt (fun s=>Real.log (p (s,C x))) (-ColdStartV13.VisitChartDivergence.div W (C x) -
      fderiv ℝ (Real.log ∘ slice p t) (C x) (W (C x))) t)
    (hMat : HasDerivAt (fun s=>T (s,tangent t (C x) (W (C x)) s)) (M (C x)) t) :
    G x = M (C x)-conv (slice p t) (slice T t) W (C x) := by
  let H := M (C x)-conv (slice p t) (slice T t) W (C x)
  have h := weighted p T t (C x) W (M (C x)) hP hT hpos hPDE hMat
  have hjac := (hG.const_mul j).congr_of_eventuallyEq
    (Eventually.of_forall (fun s=>show p (s,C x)*T (s,C x)=j*(raw s x*T (s,C x)) by rw [hchart]; ring))
  have he := hjac.unique h
  rw [hchart t,←mul_assoc] at he
  exact mul_left_cancel₀ (mul_ne_zero hj hraw) he

variable [MeasurableSpace E] [BorelSpace E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- The input DCT was proved on the actual raw law. Change variables back and
remove convection by its *zero integral*, not by discarding it pointwise. -/
theorem expectation (C : E≃E) (μ : Measure E) (T : ℝ→ℝ) (G M V : E→ℝ) (t : ℝ)
    (hC : Measurable (⇑C)) (hD : HasDerivAt T (∫ x,G x ∂μ) t)
    (he : ∀ x,G x=M (C x)-V (C x)) (hm : Integrable M (μ.map C)) (hv : Integrable V (μ.map C))
    (hzero : (∫ y,V y ∂μ.map C)=0) :
    HasDerivAt T (∫ y,M y ∂μ.map C) t := by
  apply hD.congr_deriv
  calc
    (∫ x,G x ∂μ) = ∫ x,(fun y=>M y-V y) (C x) ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = ∫ y,M y-V y ∂μ.map C := (integral_map (f:=fun y=>M y-V y) hC.aemeasurable (hm.sub hv).aestronglyMeasurable).symm
    _ = _ := by rw [integral_sub hm hv,hzero,sub_zero]
end
end ColdStartV13.VisitMaterialIntegralTransfer
#print axioms ColdStartV13.VisitMaterialIntegralTransfer.rate
#print axioms ColdStartV13.VisitMaterialIntegralTransfer.expectation
