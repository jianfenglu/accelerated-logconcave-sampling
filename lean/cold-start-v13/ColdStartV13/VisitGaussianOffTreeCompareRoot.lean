import ColdStartV13.VisitGaussianOffTreeCompareVisit
import ColdStartV13.VisitGaussianNativeCenterTransfer

namespace ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.ComparisonTableTree
open Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- The original comparison root solves the initial table once, then
all roots start with the same map of already-solved forces. -/
def initial (C : Data d) (t : Task) (X Z : E) (i : Clock C.p) : State C.p d :=
  ⟨initialCfg t (fun j=>X j) (fun j=>Z j) i, fun a=>
    if a.1=0 then a.2.elim
      (fun j=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve X Z j))
      (fun _=>0)
    else 0⟩

/-- The first history center is exactly the solved native root center.
In particular the formal center error Δ is zero at its creator root. -/
theorem center_eq (C : Data d) (t : Task) (X Z : E) (i : Clock C.p) :
    center (initial C t X Z i) = C.frame.rootSolve X Z i := by
  rw [C.frame.rootSolve_eq]
  unfold center readCorrection initial initialCfg initialStored
  simp only [List.map_map,Fin.sum_univ_def]
  congr 1
end
end ColdStartV13.VisitGaussianOffTreeCompareRoot
#print axioms ColdStartV13.VisitGaussianOffTreeCompareRoot.center_eq
