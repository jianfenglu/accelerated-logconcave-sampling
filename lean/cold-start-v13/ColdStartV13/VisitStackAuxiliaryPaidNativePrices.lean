import ColdStartV13.VisitStackAuxiliaryNativePrices
import ColdStartV13.VisitStackAuxiliaryFreshENN

namespace ColdStartV13.VisitStackAuxiliaryPaidNativePrices
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitStackAuxiliaryBareGridPoint ColdStartV13.VisitStackAuxiliaryGridOmega
open ColdStartV13.VisitStackAuxiliaryTerminalCore ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime native_gains)
open ColdStartV13.VisitStackPaidRiesz ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ENNReal BigOperators
noncomputable section
/-- Actual auxiliary local score prices on the same original chart;
the strict same-bank fitted-score donor pays the explicit fresh anchor. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A→
    ∀ (step : ℕ) (t : ℝ),t∈Icc (0:ℝ) (1/2)→
    ∀ (_cl : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
      (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1),
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let K := ENNReal.ofReal (((2:ℝ)^C.L)⁻¹^target)
    ∀(θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d))
      (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) k) α b),
    let E := energy C i a Λ ζ k (zeroTime u) θ
    (avg C step Λ (E 1)≤2*K+
        (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos) ∧
    ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
      (∫⁻ x,E 1 s x p ∂Λ.fst)≤2*K+
        (4*localCap C .lag)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian (Space d)))).toReal-
          (klDiv Λ.fst ν).toReal) := by
  obtain ⟨Amin,hFresh⟩ := VisitStackAuxiliaryFreshENN.actual target
  refine ⟨Amin,?_⟩
  intro d C hA step t ht cl Λ _ ν _ hKL Ipos ζ i a k u l hr K θ hθ
  apply VisitStackAuxiliaryNativePrices.actual C step ht cl Λ ν hKL Ipos ζ i a k u K θ hθ
  intro α
  have h := hFresh C hA i a (pairTimes (zeroTime u) k) θ hθ α
  rw [←(native_gains C k u).1,←(native_gains C k u).2] at h
  exact h
end
end ColdStartV13.VisitStackAuxiliaryPaidNativePrices
#print axioms ColdStartV13.VisitStackAuxiliaryPaidNativePrices.actual
