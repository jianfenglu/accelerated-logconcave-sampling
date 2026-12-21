import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitController

namespace ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Literal frozen physical G port; numerical clock and W chronology
have no effect on this read from the original cache. -/
def Gmap (C : Data d) (n : Noise C.p d) (path : List (Edge C.p)) : E :=
  toLp 2 (n path .physical)

end
end ColdStartV13.VisitGaussianPhysicalBranch
#print axioms ColdStartV13.VisitGaussianPhysicalBranch.Gmap
