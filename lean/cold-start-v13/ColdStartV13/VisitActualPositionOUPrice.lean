import ColdStartV13.VisitPositionClockOUPrice
import ColdStartV13.VisitRetainedPositionScore

/-! The quantitative shifted OU price with its canonical projection
hypothesis discharged by the genuine normalized retained likelihood. -/
namespace ColdStartV13.VisitActualPositionOUPrice

open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockOUPrice
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitRetainedOUTimeBudget (fibreEnergy)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open scoped ENNReal ContDiff Gradient
noncomputable section

variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)

def lowerRelativeLog (ℓ : V I→V I→ℝ) (offset : ℝ → V I → ℝ) (c v p : ℝ) (q : S) : ℝ :=
  lowerLog Γ ℓ (ouPrecisionClock c v p) q.2 q.1-offset p q.2

/-- Exact physical mixed energy paid for by the true upper position score.
The lowercase offset is any position-independent choice of momentum
normalizer (e.g. the true reference-baseline normalizer). -/
theorem actual_selected_position_OU_price (ν : Measure (V I)) [IsProbabilityMeasure ν]
    (κ : Kernel (V I) (V I)) [IsMarkovKernel κ]
    (ℓ : V I→V I→ℝ) (hκ : ∀ x, κ x = (stdGaussian (V I)).tilted (ℓ x))
    (hℓ : ∀ᵐ o ∂Γ, Differentiable ℝ (fun x => ℓ x o))
    (hUpper : ∀ x, Integrable (fun o => Real.exp (ℓ x o)) Γ)
    (offset : ℝ → V I → ℝ) {c a v : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχ01 : ∀ p,0≤χ p ∧ χ p≤1) :
    let ρ := volume.restrict (Icc a (a+1))
    let f := fun q : S => upperPositionScore ℓ q.1 q.2
    let K := lowerRelativeLog ℓ offset c v
    StronglyMeasurable f → MemLp f 2 (ν ⊗ₘ κ) →
    Measurable (Function.uncurry (fibreEnergy κ f)) →
    (∀ᵐ p ∂ρ, ContDiff ℝ 2 (K p)) →
    (∀ᵐ p ∂ρ, ∀ x o, derivativeEnvelope Γ ℓ (ouPrecisionClock c v p) o x) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (K p)) (retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p))) →
    (∫ p in Icc a (a+1), χ p*(∫ o, mixedEnergy (K p) o
      ∂retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p))) ≤ 4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  intro ρ f K hfM hf hMeas hK hEnv hI
  have hProj : ∀ᵐ p ∂ρ, ∀ x o, posScore (K p) (x,o) =
      ColdStartV13.OUIntegratedMark.ouMark (κ x) (fun z => f (x,z)) (ouPrecisionClock c v p) o := by
    filter_upwards [hK,hEnv,ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc a (a+1)))] with p hp he hpr
    intro x o
    have ht := (shifted_ou_time_and_noise hc₀ hc₁ ha hpr hv).1
    rw [posScore_eq_gradient _ _ (hp.differentiable (by decide) (x,o)), hκ]
    have hEq : gradient (fun x' => K p (x',o)) x =
        gradient (lowerLog Γ ℓ (ouPrecisionClock c v p) o) x := by
      change gradient (fun x' => lowerLog Γ ℓ (ouPrecisionClock c v p) o x' - offset p o) x = _
      unfold gradient
      rw [fderiv_sub_const]
    exact hEq.trans (position_score_mark_exact Γ ℓ ht o x hℓ (hUpper x) (he x o))
  exact selected_mixed_position_OU_price ν κ f hfM hf hMeas hc₀ hc₁ ha (by linarith)
    (by linarith [hv.1]) χ hχ hχ01 K hK hProj hI

end
end ColdStartV13.VisitActualPositionOUPrice
