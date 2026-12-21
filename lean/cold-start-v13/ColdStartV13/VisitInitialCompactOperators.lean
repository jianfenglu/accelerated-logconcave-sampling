import ColdStartV13.VisitArrayConditioning
import Mathlib.Analysis.Normed.Ring.Units

open ColdStartV13.VisitArrayConditioning
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

namespace ColdStartV13.VisitInitialPhysicalPrefix
def contraction (Q K : Op) : ℝ := ∑i : Fin d,⟪e i,Q (K (e i))⟫_ℝ

end ColdStartV13.VisitInitialPhysicalPrefix

namespace ColdStartV13.VisitInitialCanonicalTail
def canonicalRootK (S D : Op) : Op := Ring.inverse (1+S)*D

theorem inverse_cont_here (S : Op) (hS : ‖S‖≤(1/256:ℝ)) :
    ContinuousAt Ring.inverse (1+S) := by
  let u := Units.oneSub (-S) (by rw [norm_neg]; linarith)
  have hu : (u:Op)=1+S := by rw [Units.val_oneSub]; abel
  rw [←hu]
  exact NormedRing.inverse_continuousAt u

end ColdStartV13.VisitInitialCanonicalTail
end

#print axioms ColdStartV13.VisitInitialPhysicalPrefix.contraction
#print axioms ColdStartV13.VisitInitialCanonicalTail.canonicalRootK
#print axioms ColdStartV13.VisitInitialCanonicalTail.inverse_cont_here
