import ColdStartV13.VisitInitialEntropyOriginalFibre
import ColdStartV13.VisitCoefficientInitialNativeLag

namespace ColdStartV13.VisitInitialEntropyLiteralSlot
open Set Finset MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialEntropyOriginalFibre ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitCoefficientInitialZeroFibre
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitFreshOutputEnergy
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

/-- The exact physical hhat_A times Delta, written with literal force and
inverse-score coefficient rows instead of a family of chosen equivalent
charts. This is the same original test, not a new marked moment. -/
def literalSlot (C : Data d) (t : ℝ) (x : X) (s : ℝ) (z zβ : X) : ℝ≥0∞ :=
  ENNReal.ofReal |∑ i : Fin d,
    (gaussianScore C t x z (true,i)+
      s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z))*
      (mark C.frame t x z .delta) i|

theorem original (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (x : X) (s : ℝ) (z zβ : X) :
    slotProduct C t x s θ z zβ=literalSlot C t x s z zβ := by
  unfold slotProduct literalSlot
  dsimp only
  apply congrArg (fun q : ℝ=>ENNReal.ofReal |q|)
  apply Finset.sum_congr rfl
  intro i _
  have hrow := VisitCoefficientInitialNativeLag.row C ht hθ (true,i) x z
  have htape := VisitCoefficientInitialNativeLag.tape_eq C ht hθ (true,i) x z
  dsimp only at hrow htape
  rw [←hrow,htape,liftMap_apply]

#print axioms original
end
end ColdStartV13.VisitInitialEntropyLiteralSlot
