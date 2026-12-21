import ColdStartV13.VisitStackAuxiliaryTerminalLDIR
import ColdStartV13.VisitStackAuxiliaryBPUpperZScore

namespace ColdStartV13.VisitStackAuxiliaryBPOldZScore
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalUpperPhysicalMarks
open ColdStartV13.VisitTerminalOriginalPhaseVectors
open ColdStartV13.VisitTerminalPaddedFrame (rho ldir)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitPostChartFourthTransport
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n

/-- The old absolute density determines exactly the manuscript ldir
mark and its packed normalized score test. Fresh added G0 is not part
of the old input density and contributes no raw derivative. -/
theorem actual (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hP : ∀y,0<f y)
    (η : Fin n→ℝ) (y : B) (v : X) :
    ⟪momentum f (ldir η) (unpack y),v⟫_ℝ=
      VisitTerminalUpperPhysicalMarks.z (f ∘ unpack) (rho η) v y := by
  let x := (equiv d n).symm y
  have hD : DifferentiableAt ℝ (Real.log ∘ f) x :=
    ((hf.log (fun z=>(hP z).ne')).differentiable (by norm_num)) x
  have h := ColdStartV13.VisitStackAuxiliaryTerminalLDIR.actual f η x v
  have hs : peek (Fin.last n) x=y.2 := congrArg Prod.snd ((equiv d n).apply_symm_apply y)
  have hQ : fderiv ℝ (Real.log ∘ (f ∘ unpack)) y (0,v)=absScore f x (0,port (Fin.last n) v) := by
    change fderiv ℝ ((Real.log ∘ f) ∘ (equiv d n).symm) y (0,v)=_
    rw [fderiv_comp y hD (equiv d n).symm.differentiableAt,ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply]
    change fderiv ℝ (Real.log ∘ f) x (unpack ((0:Y),v))=_
    change fderiv ℝ (Real.log ∘ f) x (unpack ((0:Y),v))=
      fderiv ℝ (Real.log ∘ f) x (atom (Fin.last n) v)
    rw [VisitStackAuxiliaryBPUpperZScore.unpack_spare]
  rw [show unpack y=x from rfl,h,VisitTerminalUpperPhysicalMarks.z,hQ,hs]
end
end ColdStartV13.VisitStackAuxiliaryBPOldZScore
#print axioms ColdStartV13.VisitStackAuxiliaryBPOldZScore.actual
