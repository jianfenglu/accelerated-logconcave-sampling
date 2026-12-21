import ColdStartV13.VisitMatrixCoordinates
import ColdStartV13.VisitRegularizedKlein
import ColdStartV13.VisitClockMatrixTest

/-! The actual Frobenius-coordinate test used in the precision-clock
Fubini lemma is precisely the operator trace pairing. -/
namespace ColdStartV13.VisitPhysicalTrace
open ColdStartV13.VisitClockMatrixTest ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitRegularizedKlein
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

theorem markFunctional_eq_trace (A B : Mat I) :
    markFunctional B A = tr (toOperator A*toOperator B) := by
  rw [markFunctional_apply,trace_fixed_coordinates,toCoordinates_toOperator,toCoordinates_toOperator]
  exact Fintype.sum_equiv (Equiv.prodComm I I) _ _ (fun _ => rfl)

end
end ColdStartV13.VisitPhysicalTrace
open ColdStartV13.VisitPhysicalTrace
#print axioms markFunctional_eq_trace
