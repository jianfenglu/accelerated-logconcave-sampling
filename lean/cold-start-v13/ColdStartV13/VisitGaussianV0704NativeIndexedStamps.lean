import ColdStartV13.VisitGaussianV0704NativeMomentCover
import ColdStartV13.VisitGaussianV0704Step51StableStamps

namespace ColdStartV13.VisitGaussianV0704NativeIndexedStamps
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState (GenuineBank)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace ColdStartV13.VisitGaussianV0704NativeMomentCover
open ColdStartV13.VisitArrayConditioning WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "StampStable" => VisitGaussianV0704Step51StableStamps.Stable

/-- Real creator stamps follow the same forward measured cursor used
for reference and output moment coverage. -/
def stamp (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (P : E) (t : ℕ) (g₁ g₂ : ℝ) : AddOn C B g P t g₁ g₂ where
  cert := fun {_ _} U=>StampStable U
  root := fun X i=>VisitGaussianV0704Step51StableStamps.root C X P t g₁ g₂ i
  reference := fun j hV hU=>VisitGaussianV0704Step51StableStamps.reference C hU j hV
  output := fun j hV hU=>VisitGaussianV0704Step51StableStamps.output C B g hU j hV

/-- At each exact original fixed index, use a single measured actual
cursor, with its literal same-tape birth key fixed across realizations. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) :
    ∃ k b,∃ V : Tracked C P t g₁ g₂ b k,
      VisitGaussianV0704Step47TraceMomentBranches.Good V ∧ StampStable V ∧ V.cfg.task≠.decode ∧
      ∀w,entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j=⟨k,b,V.run w⟩ :=
  indexed C B bank g hg X P t g₁ g₂ (stamp C B g P t g₁ g₂) j

end
end ColdStartV13.VisitGaussianV0704NativeIndexedStamps
#print axioms ColdStartV13.VisitGaussianV0704NativeIndexedStamps.actual
