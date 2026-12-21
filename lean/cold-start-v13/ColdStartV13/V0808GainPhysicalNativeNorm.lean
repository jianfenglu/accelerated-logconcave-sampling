import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeChronologicalBridge
namespace ColdStartV13.V0808GainPhysicalNativeNorm
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackPhysicalJetField
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "S" => State d m

/-- Taken before any scalar inequality, this literal full-program identity
is independent of the number of unselected coordinates. -/
theorem actual (s : Slots m n) (hs : s.rows.Nodup) (P : Program X n)
    (c : X×A≃X×A) (hp : ∀ y,(c y).1=y.1)
    (hO : ∀ y,(c y).2=observedArray P y)
    (hD : Differentiable ℝ c) (hC : Differentiable ℝ (fullFor s hs c))
    (x z : X) (a : ArraySpace m d) (b : Fin m→ℝ) :
    let v := fromRows (fun i=>b (label s i))
    ‖dArray (fullFor s hs c) (x,a) (lift b z)-lift b z‖^2 =
      ‖flatten (d:=d) (liftField P (colArray v z) (x,selectArray s a))‖^2 := by
  intro v
  let col := colArray v z
  let u := selectArray s a
  let G := fun w : A=>(c (x,w)).2
  let V := liftField P col (x,u)
  have hsG : G=(fun w=>observedArray P (x,w)) := funext (fun w=>hO (x,w))
  have hraw := full_array_displacement s hs c hp hD hC x a z b
  have hident : fderiv ℝ G u col-col=V :=
    congrArg (fun f : A→A=>fderiv ℝ f u col-col) hsG
  have h : dArray (fullFor s hs c) (x,a) (lift b z)-lift b z=fillArray s V :=
    hraw.trans (congrArg (fun w : A=>fillArray s w) hident)
  exact (congrArg (fun w : ArraySpace m d=>‖w‖^2) h).trans (fill_energy s hs V)

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainPhysicalNativeNorm.actual
end
end ColdStartV13.V0808GainPhysicalNativeNorm
