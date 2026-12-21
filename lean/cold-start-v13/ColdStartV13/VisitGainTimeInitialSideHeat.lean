import ColdStartV13.VisitGainTimeInitialHessian
import ColdStartV13.VisitFreshThirdCalculus

/-! The exact fixed-old-array heat potential and transported Hessian.
Here w is the original retained active root; the only position shift is
the written t*w and the heat variance is 1-t². -/
namespace ColdStartV13.VisitGainTimeInitialSideHeat
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior prior_probability)
open ColdStartV13.HeatFlowVelocity (heatPotential)
open ColdStartV13.FisherHeatPointwise (logDensity_contDiff logDensity)
open ColdStartV13.HeatEquation (density density_integrable_volume gaussian_density_contDiff_pos)
open ColdStartV13.VisitFreshThirdCalculus (second_chain)
open ColdStartV13.VisitTranslatedReferenceHessian (hess)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def potential (C : Data d) (t : ℝ) (w x : X) :=
  heatPotential (prior C) (1-t^2) (x+t • w)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w : X) :
    ContDiff ℝ 2 (potential C t w) ∧
    ∀ x u v,fderiv ℝ (fderiv ℝ (potential C t w)) x u v =
      hess (prior C) (1-t^2) (x+t • w) u v := by
  let V := heatPotential (prior C) (1-t^2)
  let E := fun x : X=>x+t • w
  let : IsProbabilityMeasure (prior C) := prior_probability C
  have hp : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hV : ContDiff ℝ 2 V := (logDensity_contDiff (prior C) hp 2).neg
  have hE : ContDiff ℝ 2 E := contDiff_id.add contDiff_const
  refine ⟨hV.comp hE,?_⟩
  intro x u v
  have hE' : fderiv ℝ E=fun _=>ContinuousLinearMap.id ℝ X := by
    funext y
    exact ((hasFDerivAt_id y).add_const (t • w)).fderiv
  have hf : fderiv ℝ V=-(fderiv ℝ (logDensity (prior C) (1-t^2))) := by
    funext y
    exact fderiv_neg
  change fderiv ℝ (fderiv ℝ (V ∘ E)) x u v=_
  rw [second_chain hV hE,hE', (hasFDerivAt_const (ContinuousLinearMap.id ℝ X) x).fderiv]
  simp only [id_apply,zero_apply,map_zero,add_zero,hf,fderiv_neg,neg_apply,hess,E]

theorem matrix (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w x u v : X) :
    fderiv ℝ (fderiv ℝ (potential C t w)) x u v=
      inner ℝ u (VisitGainTimeInitialHessian.matrix C t (x+t • w) v) :=
  ((actual C ht w).2 x u v).trans
    ((VisitGainTimeInitialHessian.actual C ht (x+t • w)).2.1 u v).symm

theorem curvature (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w x v : X) :
    0≤fderiv ℝ (fderiv ℝ (potential C t w)) x v v ∧
      fderiv ℝ (fderiv ℝ (potential C t w)) x v v≤C.a*‖v‖^2 := by
  rw [matrix C ht w x v v]
  exact (VisitGainTimeInitialHessian.actual C ht (x+t • w)).2.2 v

theorem reference (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (w : X) :
    Integrable (fun x=>Real.exp (-potential C t w x)) volume := by
  let : IsProbabilityMeasure (prior C) := prior_probability C
  have hp : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hi := (measurePreserving_add_right (volume : Measure X) (t • w)).integrable_comp_of_integrable
    (density_integrable_volume (prior C) hp)
  have he (x : X) : Real.exp (-potential C t w x)=density (prior C) (1-t^2) (x+t • w) := by
    change Real.exp (-(-Real.log (density (prior C) (1-t^2) (x+t • w))))=_
    rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos (prior C) hp).2 _)]
  rw [show (fun x : X=>Real.exp (-potential C t w x))=
    density (prior C) (1-t^2) ∘ (fun x : X=>x+t • w) from funext he]
  exact hi

#print axioms reference
#print axioms actual
#print axioms matrix
#print axioms curvature
end
end ColdStartV13.VisitGainTimeInitialSideHeat
