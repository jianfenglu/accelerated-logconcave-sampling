import ColdStartV13.V0808OriginalGainTimeBudget
import ColdStartV13.V0808SignedQOriginalSeed
import ColdStartV13.V0903OriginalSeedMaximum
import ColdStartV13.V0106PreparedOriginal

/-! The genuine Gaussian seed branch of the V01.06 gain/time bill:
the scheduled maximum, the original endpoint difference, and the
original signed clock all vanish. No positive-history predecessor or
new regularizer is used. -/
namespace ColdStartV13.V0808OriginalGainTimeSeedBill
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open V0106PrefixReceiver (Hist n theta h T M alpha maxExtended GainTimeBill)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastKernel_eq_frozenPhase pastLengths)
open PhysicalLengthReplay (seedLaw)
noncomputable section
variable {d : ℕ}

theorem maximum (C : Data d) (hist : Hist) : M C hist 0=0 := by
  let Λ := phaseLaw C.frame (n C) (theta C) hist 0
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist 0).1
  have hΛ : Λ = seedLaw d :=
    (pastKernel_eq_frozenPhase C.frame (n C) (theta C) 0 hist).symm.trans
      (VisitSharpSeed.zero_phase C.frame (n C) (theta C) (pastLengths 0 hist))
  have hSeed (P : Measure (Space d×Space d)) [IsProbabilityMeasure P]
      (hp : P=seedLaw d) : C.maximum 0 P = 0 := by
    subst P
    exact V0903OriginalSeedMaximum.actual C 0
  change (C.maximum 0 Λ).toReal=0
  rw [hSeed Λ hΛ, ENNReal.toReal_zero]

theorem actual (C : Data d) (hist : Hist) (B₀ : ℕ)
    (gainTime : ∀ {d : ℕ}, Data d → ℝ) (hη : 0 ≤ gainTime C)
    (hOld : h C 0 (pastLengths 0 hist) ≠ ⊤) :
    GainTimeBill C (V0106OriginalTerminalProjection.reads V0106PreparedOriginal.base C)
      (V0106OriginalTerminalProjection.prices B₀ gainTime C) hist 0 := by
  change alpha C * M C hist 0/2 - 6*alpha C*gainTime C*T C hist 0 ≤
    alpha C*V0106SharedMeasuredEndpoint.delta C hist 0 - V0106PreparedAggregate.root C hist 0
  rw [maximum C hist,V0106SharedMeasuredEndpoint.delta_zero C hist,
    V0808SignedQOriginalSeed.actual C hist]
  have hT := V0808OriginalGainTimeBudget.stock_nonneg C hist 0 hOld
  have hα : 0 ≤ alpha C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hPay : 0 ≤ 6*alpha C*gainTime C*T C hist 0 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) hη) hT
  simpa only [mul_zero,zero_div,zero_sub,sub_zero] using (neg_nonpos.mpr hPay)

end
end ColdStartV13.V0808OriginalGainTimeSeedBill
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeSeedBill.maximum
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeSeedBill.actual
