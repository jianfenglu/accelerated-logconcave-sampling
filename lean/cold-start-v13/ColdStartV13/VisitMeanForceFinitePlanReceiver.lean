import ColdStartV13.TransportFromLSI

namespace ColdStartV13.VisitMeanForceFinitePlanReceiver
open MeasureTheory ProbabilityTheory
open ColdStartV13.TransportFromLSI
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Pick a paid actual plan at one fixed physical position and precision.
A nonzero physical error budget absorbs the one near-infimum slack;
there is no selection of a jointly measurable family of optimum plans. -/
theorem actual (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {e : ℝ≥0∞} (he : 0<e) (he' : e≠⊤) (h : primalHalfW2Sq P Q≤e) :
    ∃ J : Measure (E×E), IsProbabilityMeasure J ∧ J.fst=P ∧ J.snd=Q ∧
      (∫⁻ z,ENNReal.ofReal (‖z.1-z.2‖^2) ∂J)≤4*e := by
  have hlt : primalHalfW2Sq P Q<e+e := h.trans_lt (ENNReal.lt_add_right he' he.ne')
  obtain ⟨U,hU⟩ := iInf_lt_iff.mp hlt
  rcases U with ⟨J,hF,hS⟩
  let hJ : IsProbabilityMeasure J := ⟨by rw [←Measure.fst_univ,hF,measure_univ]⟩
  refine ⟨J,hJ,hF,hS,?_⟩
  let d := fun z:E×E=>ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hc (z:E×E) : ENNReal.ofReal (‖z.1-z.2‖^2)=2*d z := by
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
    congr 1
    dsimp [d,halfQuadraticCost]
    ring
  change (∫⁻ z,d z ∂J)<e+e at hU
  simp_rw [hc]
  rw [lintegral_const_mul' 2 d (by simp)]
  exact (mul_le_mul' le_rfl hU.le).trans_eq (by ring)
end
end ColdStartV13.VisitMeanForceFinitePlanReceiver
#print axioms ColdStartV13.VisitMeanForceFinitePlanReceiver.actual
