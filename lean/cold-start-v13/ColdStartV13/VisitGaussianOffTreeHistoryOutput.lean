import ColdStartV13.VisitGaussianOffTreeHistoryOutputProjected
import ColdStartV13.VisitGaussianOffTreeHistoryOutputForce

namespace ColdStartV13.VisitGaussianOffTreeHistoryOutput
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeSolve
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- The original numerical output state appended after this parent
reveal. The nominal layout has exactly the same original output label;
none of the child's own private source coordinates is consulted. -/
theorem output {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b (k+1) cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G)
    (i : Clock C.p) :
    Family C (b+1) k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i)
      (fun h=>update C (VisitGaussianOffTreeLive.valid C T.ready) (s h) (S h) (G h) i) := by
  let hv := VisitGaussianOffTreeLive.valid C T.ready
  exact Family.mk (VisitGaussianOffTreeLive.output C T.ready 0 0 i)
    (fun h=>update_ready C hv (s h) (T.live h) (S h) (G h) i)
    (fun h=>update_layout C hv (s h) cfg (T.layout h) (S h) (G h) i)
    (update_center hv T S G hS hG i)
    (update_loaded hv T S G hS hG i)
    (update_force hv T S G hS hG i)

end
end ColdStartV13.VisitGaussianOffTreeHistoryOutput
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.output
