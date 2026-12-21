import ColdStartV13.VisitDerivativeBump

/-! Appendix B derivative cost on the exact, unnormalized selected
precision integral, using true retained-position Gaussian reads. -/
namespace ColdStartV13.VisitSelectedDerivativeWindow
open MeasureTheory ProbabilityTheory Real Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedDerivativeBudget ColdStartV13.VisitDerivativeWindowBudget
open ColdStartV13.VisitDerivativeBump
open scoped ENNReal ContDiff
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

set_option maxHeartbeats 200000 in
theorem selected_retained_derivative_budget (ν : Measure S) [IsProbabilityMeasure ν]
    {c v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hv : v ∈ Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (g : ℝ → A → S → ℝ)
    (hG : ∀ᵐ p ∂bumpLaw a χ, (∀ j, StronglyMeasurable (g p j)) ∧
      ∀ j x, ContDiff ℝ 1 (fun o => g p j (x,o)))
    (hNorm : ∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (g p j) 2 (retainedLower ν (ouPrecisionClock c v p)))
    (hD : ∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (g p) j i (retainedRead (ouPrecisionClock c v p) z)) (ν.prod Γ))
    (hKernel : ∀ k : A×I, MemLp
      (fun q : ℝ×S => windowDerivative g c v q.1 k q.2) 2 ((bumpLaw a χ).prod ν))
    (hInt : Integrable (fun p => ∫ o, ∑ j, (g p j o)^2
      ∂retainedLower ν (ouPrecisionClock c v p)) (bumpLaw a χ)) :
    (∫ y, ∑ k : A×I, (∫ p in Icc a (a+1), χ p*windowDerivative g c v p k y)^2 ∂ν) ≤
      (4*v^2)*(∫ p in Icc a (a+1),
        χ p*(∫ o, ∑ j, (g p j o)^2 ∂retainedLower ν (ouPrecisionClock c v p))) := by
  obtain ⟨hF,hMass⟩ := bumpLaw_subprobability a χ fun p => (hχ p).2
  let : IsFiniteMeasure (bumpLaw a χ) := hF
  have hp := bumpLaw_supported a χ
  have h := retained_shifted_window_budget ν (bumpLaw a χ) hMass hc₀ hc₁ ha hp hv g hG hNorm hD hKernel hInt
  have he (k : ℝ → ℝ) := bumpLaw_integral a χ k hχM fun p => (hχ p).1
  simpa only [he] using h

end
end ColdStartV13.VisitSelectedDerivativeWindow

open ColdStartV13.VisitSelectedDerivativeWindow
#print axioms selected_retained_derivative_budget
