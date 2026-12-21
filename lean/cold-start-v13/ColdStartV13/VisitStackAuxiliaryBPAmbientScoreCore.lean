import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitStackAuxiliaryBPAmbientScore
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitComplementDensity
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "T" => State d (n+1)

/-- Literal relative density used by every original packed upper mark. -/
def rel (g : T→ℝ) (J : X→ℝ) (z : T) :=
  Real.log (g z)+J z.1-Real.log (stdDensity z.2)

theorem form (g : T→ℝ) (J : X→ℝ) (z : T) :
    rel g J z=Real.log (g z)+J z.1-Real.log (stdDensity z.2) := rfl

end
end ColdStartV13.VisitStackAuxiliaryBPAmbientScore
#print axioms ColdStartV13.VisitStackAuxiliaryBPAmbientScore.form
