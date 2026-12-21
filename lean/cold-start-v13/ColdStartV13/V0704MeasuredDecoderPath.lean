import ColdStartV13.V0704CanonicalCenters
import ColdStartV13.V0704CanonicalFittedLaw
import ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS

/-! The genuinely unconditioned first comparison leaf, not a new draw. -/
namespace ColdStartV13.V0704MeasuredDecoderPath
open ClockScheduledHstarPrice VisitController VisitArrayConditioning VisitGaussianSupply
open VisitGaussianOffTreeCompareVisit (ClockBank)
open VisitGaussianOffTreeHistoryState (GenuineBank)
open VisitGaussianV0704Step86DecoderCenterRMS (exactCmp)
open V0704FittedDecoderPath (path fittedLaw)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E

/-- No fresh-kernel assumption or error input: original comparison first leaf
on the actual tape has exactly the law of the fitted Markov chain evaluated
in V0704FittedDecoderPath. -/
theorem native_first_leaf (C : Data d) (B : ClockBank d) (hB : GenuineBank C B) (X : E)
    (t : ℕ) (g₁ g₂ : ℝ) :
    ((γ).prod (baseMeasure d)).map (exactCmp C B X t g₁ g₂)=fittedLaw C X (C.k/2-1) := by
  let n := C.k/2-1
  have hl : (path C.p n).length≤C.k/2-1 := by simp [path,n]
  exact (V0704CanonicalCenters.actual_pair C B hB X (firstRoot C.p) (first_in _ C.p1)
    (path C.p n) hl t g₁ g₂).trans (canonical_fitted C X n le_rfl)

end
end ColdStartV13.V0704MeasuredDecoderPath
#print axioms ColdStartV13.V0704MeasuredDecoderPath.native_first_leaf
