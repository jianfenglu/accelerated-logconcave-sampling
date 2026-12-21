import ColdStartV13.VisitMeanForcePressureAvCore
import ColdStartV13.VisitMeanForceActualPaidFrontier

/-! Manuscript (eq:pressure): the native conditional pressure is
averaged at the literal sampled length and position. The auxiliary
precision and the pointwise coupling choices are absent from this
final observable. -/
namespace ColdStartV13.VisitMeanForceActualPressureAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitMeanForcePressurePolynomial
open ColdStartV13.VisitMeanForceSurvivalBudget (pressureT)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) (ζ : Reduction C.p C.H) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ξ : ℝ), 0<ξ → ξ≤1/2 →
    (∫⁻S,∫⁻x,VisitMeanForceFrontierPressure.pressure C ζ (Λ.condKernel x) x S ξ ∂Λ.fst ∂law d step) ≤
      qPolynomial C.q⁻¹*
        (ENNReal.ofReal (ξ^2)*Data.excess Λ ν+ENNReal.ofReal C.a*pressureT C step Λ ν Ipos) := by
  obtain ⟨Amin,hP⟩ := VisitMeanForceActualPaidFrontier.actual
  refine ⟨Amin,?_⟩
  intro d C hC step ζ Λ hΛ ν hν hKL Ipos ξ hξ hξ₁
  obtain ⟨u,hu⟩ := hP C hC ζ Λ ξ hξ hξ₁
  exact VisitMeanForcePressureAvCore.actual C step ζ Λ ν hKL Ipos ξ u
    (fun S x=>VisitMeanForceFrontierPressure.pressure C ζ (Λ.condKernel x) x S ξ)
    (fun {S} hS x {p} hp=>hu x (S:=S) (p:=p) hS hp)

#print axioms actual
end
end ColdStartV13.VisitMeanForceActualPressureAverage
