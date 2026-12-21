import ColdStartV13.V0808GainChronologicalGainOnly
import ColdStartV13.V0808GainAllPathNative
import ColdStartV13.StandardAxiomAudit

/-! Final join. The chronological result is checked independently in GainOnly.
This compatibility module retains the original public declaration names. -/
namespace ColdStartV13.V0808GainChronologicalClosed
open Set MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open V0808GainAllPathReceiver (gainAll)
open V0106PrefixReceiver (n theta T)
open V0106EndToEndReceiver (admissible)
open V0808GainTimeSharedCoefficient (QEnvelope shared gain_le time_le)
open private common_budget from ColdStartV13.V0808GainAllPathReceiver
open private envelope_max from ColdStartV13.V0808GainAllPathNative
noncomputable section

/-- The native original V01.06/V01.07 endpoint, using the completed
chronological and full-tree proofs and their exactly shared coefficient. -/
theorem actual :
    ∃ A : ℕ,0<ConditionDispatch.finalConstant A ∧ ∀ d : ℕ,V0107Main.NativeMain A d := by
  obtain ⟨K,A,hFull⟩ := V0808GainStarHfull.actual
  obtain ⟨N,hGain⟩ := hGain
  let c : ∀ {d : ℕ},Data d→ℝ := fun C=>shared (gainAll gain C) (V0808GainStarNormalPoly.coefficient K C)
  have hc : QEnvelope c admissible := envelope_max _ _
    (V0808GainAllPathReceiver.envelope gain (envelope admissible)) (V0808GainStarNormalPoly.envelope K admissible)
  refine V0808OriginalGainTimeNative.native c hc ⟨max N A,?_⟩
  intro d _ C hA hAdm hist step hj D Λ μ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  have hd : 0<d := hAdm.2.1
  have hR := hGain C ((le_max_left _ _).trans hA) hd hist step
  have hL := hFull C ((le_max_right _ _).trans hA) hAdm hist step
  have hT : 0≤T C hist (step+1) := (common_budget C hist step).2.2.2.2
  refine ⟨fun r=>(hR r).trans ?_,hL.trans ?_⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (gain_le _ _) hT)
  · exact mul_le_mul_of_nonneg_right (time_le _ _) hT

end
end ColdStartV13.V0808GainChronologicalClosed
#assert_standard_axioms ColdStartV13.V0808GainChronologicalClosed.actual
