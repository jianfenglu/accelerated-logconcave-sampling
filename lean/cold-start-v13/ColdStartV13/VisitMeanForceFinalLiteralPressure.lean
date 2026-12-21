import ColdStartV13.VisitMeanForceActualPressureAverage
import ColdStartV13.VisitMeanForceLiteralPressureSample

/-! Manuscript eq:pressure with the literal normalized comparison
impulse conditional mean, original sample-length law, and original
heat potential. The gap is nonnegative, so no finiteness or
measurable minimizer is needed to state its positive integral bound. -/
namespace ColdStartV13.VisitMeanForceFinalLiteralPressure
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitMeanForceOriginalPairColumn (ones)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitMeanForceLiteralPressureRead (g)
open ColdStartV13.VisitMeanForcePressurePolynomial (qPolynomial)
open ColdStartV13.VisitMeanForceSurvivalBudget (pressureT)
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatFlowVelocity ColdStartV13.ScoreAlgebra
open scoped ENNReal
noncomputable section

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ], HasMoment Λ →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
        ∀ (Ipos : ℝ≥0∞) (ξ : ℝ), 0<ξ → ξ≤1/2 →
    (∫⁻S,∫⁻x,ENNReal.ofReal (ξ*forceGap (heatPotential (prior C) 1) x
      (gradient (heatPotential (prior C) 1) x) (g C.frame C.H (Λ.condKernel x) x S) ξ)
      ∂Λ.fst ∂law d step) ≤
      qPolynomial C.q⁻¹*(ENNReal.ofReal (ξ^2)*Data.excess Λ ν+
        ENNReal.ofReal C.a*pressureT C step Λ ν Ipos) := by
  obtain ⟨Amin,hA⟩ := VisitMeanForceActualPressureAverage.actual
  refine ⟨Amin,?_⟩
  intro d C hC step Λ hΛ hMoment ν hν hKL Ipos ξ hξ hξ₁
  rw [←VisitMeanForceLiteralPressureSample.same_average C step Λ hMoment ξ]
  exact hA C hC step (ones C.p C.H) Λ ν hKL Ipos ξ hξ hξ₁

#print axioms actual
end
end ColdStartV13.VisitMeanForceFinalLiteralPressure
