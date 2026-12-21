import ColdStartV13.VisitImpulseNativeHhatFibreFinite
import ColdStartV13.VisitImpulseNativeAvLengthSupport

namespace ColdStartV13.VisitImpulseNativePaidClockDomain
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.OuterTableColumns
noncomputable section

/-- The original quantitative same-law lag bill pays each fixed
clock on the true sampled length/precision/old-position measure.
The exceptional position set is not made uniform in clock time. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ}
    (C : Data d) (_hA : Amin≤C.A) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤)
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (t : ℝ),
    let clock : C.ClockChoice :=
      fun _ _=>⟨max 0 (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
    ∀ᵐ s ∂VisitLengthDensity.law d step,∀ᵐ p ∂bracketMeasure (C.L:ℝ),∀ᵐ x ∂Λ.fst,
        VisitCoefficientLocalEndpoint.energy C clock i a false .lag Λ ζ 1 s x p≠⊤ := by
  obtain ⟨Amin,HA⟩ := VisitImpulseNativeHhatFibreFinite.actual
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step i a ζ t clock
  have ht : (0:ℝ)∈Icc (0:ℝ) (1/2) := ⟨le_rfl,by norm_num⟩
  filter_upwards [VisitImpulseNativeAvLengthSupport.length_positive d step] with s hs
  exact HA C hA Λ ν hKL ht clock i a ζ hs

end
end ColdStartV13.VisitImpulseNativePaidClockDomain
#print axioms ColdStartV13.VisitImpulseNativePaidClockDomain.actual
