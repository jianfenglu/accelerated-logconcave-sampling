import ColdStartV13.V0106PreparedOriginal
import ColdStartV13.V0106FinalComposition

/-! The only remaining input to the native statement is the original gain/time
estimate and its numerical bound on that very coefficient. -/
namespace ColdStartV13.V0106GainTimeCompletion
open ClockScheduledHstarPrice (Data)
open V0106EndToEndReceiver (admissible GainTime)
noncomputable section

/-- Use a single original gain/time coefficient from the V08 estimate. The V09
projection supplies its own coefficient; the V08 bill is used on that same
calibrated record. No root read or stock receipt is an extra argument. -/
theorem native_of_original_gain (gainTime : ∀ {d : ℕ}, Data d → ℝ)
    (hSmall : ∃ N : ℕ, ∀ {d : ℕ} (C : Data d), N ≤ C.A → admissible C →
      6 * gainTime C ≤ 1 / 33554432)
    (hGain : ∀ B₀ : ℕ,
      GainTime (V0106OriginalTerminalProjection.reads V0106PreparedOriginal.base)
        (V0106OriginalTerminalProjection.prices B₀ gainTime)) :
    ∃ A : ℕ, 0 < ConditionDispatch.finalConstant A ∧ ∀ d : ℕ, V0107Main.NativeMain A d := by
  obtain ⟨B₀, close⟩ :=
    V0106FinalComposition.native_of_remaining V0106PreparedOriginal.base gainTime
  exact close
    (V0106PreparedOriginal.actual B₀ gainTime
      (V0106PreparedOriginal.calibrate_of_gainSmall B₀ gainTime hSmall))
    (hGain B₀)

end
end ColdStartV13.V0106GainTimeCompletion

#assert_standard_axioms ColdStartV13.V0106GainTimeCompletion.native_of_original_gain
#print axioms ColdStartV13.V0106GainTimeCompletion.native_of_original_gain
