import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPositiveClockJac
import ColdStartV13.VisitCoefficientConcreteInitial

namespace ColdStartV13.V0808DirectPositiveClockInverse
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V0808DirectPositiveClockJac
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitInitialPhysicalMarks
open ColdStartV13.ImplicitRowBlockLift
open scoped ContDiff
noncomputable section

variable {d : ℕ}
local notation "W" => V (Bool×Fin d)
local notation "Op" => W→L[ℝ]W
local notation "I" => Icc (0:ℝ) (1/2)

def physicalJac (C₀ : Data d) (a : ℝ×W) : Op :=
  1+jac (displacement C₀) a.1 a.2

def inverseRow (C₀ : Data d) (a : ℝ×W) : Op :=
  (Ring.inverse (physicalJac C₀ a)-ContinuousLinearMap.id ℝ W).adjoint

theorem physicalJac_smooth (C₀ : Data d) : ContDiff ℝ 2 (physicalJac C₀) := by
  let J := (ContinuousLinearMap.compL ℝ W (ℝ×W) W).flip (ContinuousLinearMap.inr ℝ ℝ W)
  have hD : ContDiff ℝ 2 (fderiv ℝ (displacement C₀)) :=
    (displacement_smooth C₀).fderiv_right (m:=2) (by norm_num)
  have h : ContDiff ℝ 2 (fun a=>1+J (fderiv ℝ (displacement C₀) a)) :=
    contDiff_const.add (J.contDiff.comp hD)
  exact h

/-- Invertibility of the actual physical block Jacobian at every supported
clock point, using the true original scheduled chart, not a proxy cap. -/
theorem physicalJac_unit (C₀ : Data d) {t : ℝ} (ht : t∈I) (y : W) :
    IsUnit (physicalJac C₀ (t,y)) := by
  have hA : 90≤C₀.A := by have := C₀.hA; omega
  obtain ⟨E,hE,hD,hI⟩ := (scheduled_initial_physical_score hA C₀.k16 rfl C₀.cut
    C₀.hk C₀.hU C₀.hsc C₀.hlip C₀.x₀ C₀.hmode ht (0 : W)).1
  let P : W→W := fun z=>displacement C₀ (t,z)
  have he : (⇑E : W→W)=fun z=>z+P z := funext hE
  have hP : Differentiable ℝ P :=
    ((displacement_smooth C₀).differentiable (by norm_num)).comp
      ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun x : W=>(t,x))).differentiable_one)
  have hder := ((hasFDerivAt_id y).add (hP y).hasFDerivAt).fderiv
  change fderiv ℝ (fun z=>z+P z) y=ContinuousLinearMap.id ℝ W+fderiv ℝ P y at hder
  have hslice : fderiv ℝ P y=jac (displacement C₀) t y :=
    jac_slice ((displacement_smooth C₀).differentiable (by norm_num)) t y
  rw [←he,hslice] at hder
  change fderiv ℝ E.toEquiv y=physicalJac C₀ (t,y) at hder
  obtain ⟨h₁,h₂⟩ := pointwise_inverse E.toEquiv
    (hD.differentiable (by norm_num)) (hI.differentiable (by norm_num)) y
  let J := fderiv ℝ E.toEquiv.symm (E y)
  let u : Opˣ := ⟨fderiv ℝ E.toEquiv y,J,h₁,h₂⟩
  exact ⟨u,hder⟩

theorem inverseRow_smoothAt (C₀ : Data d) {a : ℝ×W} (ha : a.1∈I) :
    ContDiffAt ℝ 2 (inverseRow C₀) a := by
  obtain ⟨u,hu⟩ := physicalJac_unit C₀ ha a.2
  have hinv : ContDiffAt ℝ 2 Ring.inverse (physicalJac C₀ a) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  let A := (ContinuousLinearMap.adjoint : Op≃ₗᵢ[ℝ]Op).toContinuousLinearEquiv.toContinuousLinearMap
  have hJ := (hinv.comp a (physicalJac_smooth C₀).contDiffAt).sub
    (contDiffAt_const (c:=ContinuousLinearMap.id ℝ W))
  exact A.contDiff.contDiffAt.comp a hJ

/-- The locally smooth joint row is literally the original fixed-clock row.
This is the exact r=1 branch, not a surrogate inverse score. -/
theorem slice (C₀ : Data d) (t : ℝ) (y : W) :
    VisitCoefficientConcreteInitial.matrix C₀ t y=inverseRow C₀ (t,y) := by
  unfold VisitCoefficientConcreteInitial.matrix physicalN
  simp only [inv_one,one_smul,C_one,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
  change (Ring.inverse ((1:Op)+fderiv ℝ
    (includeBlock true ∘ VisitInitialPhysicalMarks.read C₀.frame t false) y)-
      ContinuousLinearMap.id ℝ W).adjoint =
    (Ring.inverse ((1:Op)+jac (displacement C₀) t y)-ContinuousLinearMap.id ℝ W).adjoint
  exact congrArg (fun D : Op=>(Ring.inverse ((1:Op)+D)-ContinuousLinearMap.id ℝ W).adjoint)
    (spatial_displacement C₀ t y).symm

#print axioms physicalJac_smooth
#print axioms physicalJac_unit
#print axioms inverseRow_smoothAt
#print axioms slice
end
end ColdStartV13.V0808DirectPositiveClockInverse

#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockInverse.inverseRow_smoothAt

#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockInverse.slice
