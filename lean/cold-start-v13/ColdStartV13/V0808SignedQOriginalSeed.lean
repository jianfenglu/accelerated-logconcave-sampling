import ColdStartV13.V0106PreparedAggregate
import ColdStartV13.V0106SeedSignedClock
import ColdStartV13.VisitSharpSeed

/-! The signed original Q vanishes at the genuine Gaussian entrance.
This is the seed branch of the exact readback, not a continuation via
a fictitious predecessor of history zero. -/
namespace ColdStartV13.V0808SignedQOriginalSeed
open MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open V0106PrefixReceiver (Hist n theta)
open VisitArrayConditioning (Space)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastLengths pastKernel_eq_frozenPhase)
noncomputable section
variable {d : ℕ}

theorem actual (C : Data d) (hist : Hist) : V0106PreparedAggregate.root C hist 0=0 := by
  let Λ := phaseLaw C.frame (n C) (theta C) hist 0
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist 0).1
  let γ := stdGaussian (Space d)
  have hΛ : Λ=γ.prod γ :=
    (pastKernel_eq_frozenPhase C.frame (n C) (theta C) 0 hist).symm.trans
      (VisitSharpSeed.zero_phase C.frame (n C) (theta C) (pastLengths 0 hist))
  have hSeed (μ : Measure (Space d×Space d)) [IsProbabilityMeasure μ]
      (hμ : μ=γ.prod γ) (s p : ℝ) :
      VisitEdropInitialCompactSigned.value (h:=n C) C.frame μ (s,p)=0 := by
    subst μ
    exact V0106SeedSignedClock.actual (h:=n C) C.frame γ s p
  unfold V0106PreparedAggregate.root
  exact integral_eq_zero_of_ae (ae_of_all _ (fun s=>
    integral_eq_zero_of_ae (ae_of_all _ (fun p=>hSeed Λ hΛ s p))))

end
end ColdStartV13.V0808SignedQOriginalSeed
#assert_standard_axioms ColdStartV13.V0808SignedQOriginalSeed.actual
