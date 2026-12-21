import ColdStartV13.VisitActualPositionOUPrice
import ColdStartV13.VisitRetainedLikelihoodBridge

/-! The upper x-score and the lower mixed momentum derivative in the
Appendix-B time price are from a single actual retained density family. -/
namespace ColdStartV13.VisitClockPositionInput
open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitActualPositionOUPrice (lowerRelativeLog actual_selected_position_OU_price)
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUTimeBudget (fibreEnergy)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitSpareMehlerMark (retained_law_likelihood_tilt)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.RetainedWarmLikelihood (ell retainedLaw)
open private tilted_const_add from ColdStartV13.GainHeatTiltLaw
open scoped ContDiff Gradient
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

theorem relative_joint_likelihood_tilt (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {β : ℝ} (hβ : β^2<1) (x : X) :
    Integrable (fun o => exp (relativeJointLog κ A β x o)) Γ ∧
      retainedLaw (κ x) β = (stdGaussian X).tilted (relativeJointLog κ A β x) := by
  obtain ⟨hI,hL⟩ := retained_law_likelihood_tilt (κ x) hβ
  refine ⟨?_,?_⟩
  · simpa only [relativeJointLog,Real.exp_add] using hI.const_mul (exp (A x))
  · rw [hL]
    change (stdGaussian X).tilted (ell (κ x) β) =
      (stdGaussian X).tilted (fun o => A x+ell (κ x) β o)
    exact (tilted_const_add Γ (A x) (ell (κ x) β)).symm

theorem actual_clock_position_input (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v β : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hβ₀ : 0<β) (hβ : β^2<1) (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
    (A : X→ℝ) (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1) :
    let hi := ν ⊗ₘ κhi
    let ρ := volume.restrict (Icc a (a+1))
    let t := ouPrecisionClock c v
    let L := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*β))
    let f := fun q : S => upperPositionScore L q.1 q.2
    (∀ᵐ o ∂Γ, Differentiable ℝ (fun x => L x o)) →
    StronglyMeasurable f → MemLp f 2 hi →
    Measurable (Function.uncurry (fibreEnergy κhi f)) →
    (∀ᵐ p ∂ρ, ContDiff ℝ 2 (G p)) →
    (∀ᵐ p ∂ρ, ∀ x o, derivativeEnvelope Γ L (t p) o x) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower hi (t p))) →
    (∫ p, χ p*(∫ o, mixedEnergy (G p) o ∂retainedLower hi (t p)) ∂ρ) ≤
      4*v^2*(∫ q, ‖f q‖^2 ∂hi) := by
  intro hi ρ t L G f hD hF hLp hMeas hK hEnv hI
  let off : ℝ → X → ℝ := fun p => gaussianObservationOffset (t p)
  let R := lowerRelativeLog L off c v
  have hEq : ∀ᵐ p ∂ρ, R p = G p := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc a (a+1)))]
      with p hp
    funext q
    exact tied_likelihood_lower_log κ A (shifted_ou_time_and_noise hc₀ hc₁ ha hp hv).1 hβ₀ hβ q.1 q.2
  have hκ (x : X) : κhi x = ((stdGaussian X).tilted (L x)) :=
    (hHi x).trans (relative_joint_likelihood_tilt κ A hβ x).2
  have hInt (x : X) : Integrable (fun o => exp (L x o)) Γ :=
    (relative_joint_likelihood_tilt κ A hβ x).1
  have hR : ∀ᵐ p ∂ρ, ContDiff ℝ 2 (R p) := by
    filter_upwards [hEq,hK] with p he hk
    rwa [he]
  have hIR : ∀ᵐ p ∂ρ, Integrable (mixedEnergy (R p)) (retainedLower hi (t p)) := by
    filter_upwards [hEq,hI] with p he hi'
    rwa [he]
  have hh := actual_selected_position_OU_price ν κhi L hκ hD hInt off hc₀ hc₁ ha hv
    χ hχM hχ hF hLp hMeas hR hEnv hIR
  have hR₀ : (∫ p, χ p*(∫ o, mixedEnergy (R p) o ∂retainedLower hi (t p)) ∂ρ) =
      ∫ p, χ p*(∫ o, mixedEnergy (G p) o ∂retainedLower hi (t p)) ∂ρ :=
    integral_congr_ae (hEq.mono fun p hp => by
      change χ p*(∫ o, mixedEnergy (R p) o ∂retainedLower hi (t p)) =
        χ p*(∫ o, mixedEnergy (G p) o ∂retainedLower hi (t p))
      rw [hp])
  exact hR₀ ▸ hh

end
end ColdStartV13.VisitClockPositionInput
