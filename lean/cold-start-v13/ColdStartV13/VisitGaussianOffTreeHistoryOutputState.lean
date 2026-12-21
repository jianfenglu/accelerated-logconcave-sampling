import ColdStartV13.VisitGaussianOffTreeHistoryState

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

def rebuild (C : Data d) (s : State C.p d) (S G : E) : Cube C.p→Stored C.p d :=
  gridRows C.q C.L s.cfg (fun j=>S j) (fun j=>G j)

def solved (C : Data d) {r R δ : ℝ} (h : Valid C r R δ) (s : State C.p d) (S G : E) : Cube C.p→E :=
  forceFit C h (center s) (normalizedW C s S,G)

def update (C : Data d) {r R δ : ℝ} (h : Valid C r R δ) (s : State C.p d)
    (S G : E) (i : Clock C.p) : State C.p d :=
  VisitGaussianOffTreeCompareVisit.output s (rebuild C s S G) (solved C h s S G) i

theorem update_ready (C : Data d) {r R δ : ℝ} (hv : Valid C r R δ)
    {b k : ℕ} (s : State C.p d) (h : Ready C b (k+1) s.cfg) (S G : E) (i : Clock C.p) :
    Ready C (b+1) k (update C hv s S G i).cfg :=
  VisitGaussianOffTreeLive.output C h (fun j=>S j) (fun j=>G j) i

theorem update_layout (C : Data d) {r R δ : ℝ} (hv : Valid C r R δ)
    (s : State C.p d) (cfg : Config C.p d) (h : layout s.cfg=layout cfg)
    (S G : E) (i : Clock C.p) :
    layout (update C hv s S G i).cfg=layout (outputCfg cfg (gridRows C.q C.L cfg 0 0) i) :=
  VisitGaussianOffTreeLayout.output C.q C.L h (fun j=>S j) (fun j=>G j) 0 0 i

end
end ColdStartV13.VisitGaussianOffTreeHistoryOutput
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.update_ready
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.update_layout
