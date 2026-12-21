import ColdStartV13.VisitImpulseClockCharges
import ColdStartV13.VisitEdropClockPriceFinite
import ColdStartV13.VisitImpulseLocalAvTailSize
import ColdStartV13.VisitImpulseClockQEnvelopeCoefficients

namespace ColdStartV13.VisitImpulseClockQEnvelope
open MeasureTheory
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.VisitImpulseClockEstimates
open scoped ENNReal
noncomputable section

theorem cutoff {d : ℕ} (C : Data d) :
    ENNReal.ofReal (VisitLengthEnds.cutoffConstant C.L)≤cutAt C.q⁻¹ := by
  have hL : 0≤(C.L:ℝ) := by positivity
  have hb := VisitImpulseLocalAvTailSize.bits C
  unfold VisitLengthEnds.cutoffConstant cutAt
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤64)) 4) (by norm_num))

theorem root_eq {d : ℕ} (C : Data d) : rootPrice C=rootAt C.q⁻¹ := rfl

theorem score_le {d : ℕ} (C : Data d) : localScorePrice C≤scoreAt C.q⁻¹ := by
  unfold localScorePrice scoreAt VisitImpulseLocalClockActualSelected.onePolynomial
  exact mul_le_mul' le_rfl
    (add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' (cutoff C) le_rfl) le_rfl)) le_rfl)

theorem lag_le {d : ℕ} (C : Data d) : localLagPrice C≤lagAt C.q⁻¹ := by
  unfold localLagPrice lagAt VisitImpulseNativeHhatManuscriptPrice.price
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' (cutoff C) le_rfl) le_rfl)

/-- Explicit O_q envelope for the exact clock-only same-sample
initial/local bound. The occurrence of the scheduled L in the cutoff
is the only replacement, discharged by the original L≤q⁻³ donor. -/
theorem actual {d : ℕ} (C : Data d) : clockPrice C≤qEnvelope C.q⁻¹ := by
  unfold clockPrice qEnvelope
  rw [root_eq C]
  exact add_le_add (add_le_add le_rfl (score_le C)) (lag_le C)

#print axioms cutoff
#print axioms root_eq
#print axioms score_le
#print axioms lag_le
#print axioms actual
end
end ColdStartV13.VisitImpulseClockQEnvelope

#assert_standard_axioms ColdStartV13.VisitImpulseClockQEnvelope.actual
