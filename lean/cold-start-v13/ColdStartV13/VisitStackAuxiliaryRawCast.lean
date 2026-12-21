import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitRetainedArrayBayes
import ColdStartV13.VisitSubarrayCoordinates

namespace ColdStartV13.VisitStackAuxiliaryRawCast
open MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitSubarrayCoordinates
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def castArray {n m : ℕ} (h : n=m) (z : ArraySpace n d) : ArraySpace m d := h ▸ z

theorem cast_source {n m : ℕ} (eqn : n=m) (μ : Measure X) (e : Fin n→ℝ) (β : ℝ) :
    ((sourceRetainedJoint μ (lift e) β).fst).map (castArray eqn)=
      (sourceRetainedJoint μ (lift (fun j=>e (j.cast eqn.symm))) β).fst := by
  subst m
  change ((sourceRetainedJoint μ (lift e) β).fst).map id=
    (sourceRetainedJoint μ (lift e) β).fst
  rw [Measure.map_id]

theorem cast_observed {n m : ℕ} (eqn : n=m) (η : Fin n→ℝ) (β : ℝ) :
    (fun j : Fin (m+1)=>observedColumn (spareCompletion η) (Fin.last n) β
      (j.cast (congrArg (·+1) eqn).symm))=
      observedColumn (spareCompletion (fun j=>η (j.cast eqn.symm))) (Fin.last m) β := by
  subst m
  rfl


end
end ColdStartV13.VisitStackAuxiliaryRawCast
#print axioms ColdStartV13.VisitStackAuxiliaryRawCast.cast_source
#print axioms ColdStartV13.VisitStackAuxiliaryRawCast.cast_observed
