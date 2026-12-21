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

-- Elaboration must not expand the numerical fixed-point solver when
-- checking a Borel composition with its already named continuity.
attribute [local irreducible] VisitGaussianOffTreeSolve.forceFit

theorem solved_measurable {H : Type*} [MeasurableSpace H] {C : Data d}
    {r R δ : ℝ} (hv : Valid C r R δ) {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G)
    (j : Cube C.p) : Measurable (fun h=>solved C hv (s h) (S h) (G h) j) := by
  let X := fun h : H=>center (s h)
  let W := fun h : H=>normalizedW C (s h) (S h)
  let I := fun h : H=>(X h,(W h,G h))
  let F := fun z : E×(E×E)=>forceFit C hv z.1 z.2 j
  have hX : Measurable X := center_measurable T
  have hW : Measurable W := normalized_measurable T S hS
  have hI : Measurable I := hX.prodMk (hW.prodMk hG)
  have hF : Measurable F := (force_continuous C hv j).measurable
  change Measurable (F ∘ I)
  exact hF.comp hI

theorem update_force {H : Type*} [MeasurableSpace H] {C : Data d}
    {r R δ : ℝ} (hv : Valid C r R δ) {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G)
    (i : Clock C.p) (a : Addr C.p) :
    Measurable (fun h=>(update C hv (s h) (S h) (G h) i).forces a) := by
  change Measurable (fun h=>appendForces (s h) (solved C hv (s h) (S h) (G h)) a)
  exact measured_forces T _ (solved_measurable hv T S G hS hG) a

end
end ColdStartV13.VisitGaussianOffTreeHistoryOutput
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.solved_measurable
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.update_force
