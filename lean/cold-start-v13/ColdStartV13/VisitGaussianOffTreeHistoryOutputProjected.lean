import ColdStartV13.VisitGaussianOffTreeHistoryOutputState
import ColdStartV13.VisitGaussianOffTreeHistoryOutputCore
import ColdStartV13.VisitGaussianOffTreeHistoryOutputAppend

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

theorem update_center {H : Type*} [MeasurableSpace H] {C : Data d}
    {r R δ : ℝ} (hv : Valid C r R δ) {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G) (i : Clock C.p) :
    Measurable (fun h=>toLp 2 (update C hv (s h) (S h) (G h) i).cfg.row.center : H→E) :=
  grid_center T S G hS hG (outIndex i)

theorem update_loaded {H : Type*} [MeasurableSpace H] {C : Data d}
    {r R δ : ℝ} (hv : Valid C r R δ) {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G)
    (i : Clock C.p) (a : Addr C.p) :
    Measurable (fun h=>loadCenter (update C hv (s h) (S h) (G h) i).cfg a) :=
  measured_loaded T (fun h=>rebuild C (s h) (S h) (G h)) (grid_center T S G hS hG) i a


end
end ColdStartV13.VisitGaussianOffTreeHistoryOutput
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.update_center
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.update_loaded
