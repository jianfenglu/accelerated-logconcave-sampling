import ColdStartV13.VisitClockCurvatureInput
import ColdStartV13.VisitClockPositionInput
import ColdStartV13.VisitClockPositionPricing
import ColdStartV13.VisitPositionAugmentedHessian

/-! Appendix B's two priced clock costs on the same physical retained
likelihood, with the canonical augmented Hessian factor. -/
namespace ColdStartV13.VisitActualClockPositionPricing
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_continuous)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitClockCurvatureInput (actual_clock_curvature_input)
open ColdStartV13.VisitClockPositionInput (actual_clock_position_input)
open ColdStartV13.VisitClockPositionPricing (actual_clock_position_price)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore derivativeEnvelope)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedOUTimeBudget (fibreEnergy)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitPositionBesselMark (marks)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ContDiff
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Op" => (X →L[ℝ] X)
local notation "Mark" => I ⊕ (I×I)
local notation "Γ" => stdGaussian X

/-- The two HS terms in the source are charged to actual upper
momentum-curvature and position energies, not comparison premises.
Local smoothness and Bochner moment/differentiation inputs remain explicit. -/
theorem actual_clock_augmented_position_price (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v β : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hβ₀ : 0<β) (hβ : β^2<1) (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 1 N)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1) :
    let μ := ν ⊗ₘ κhi
    let ρ := volume.restrict (Icc a (a+1))
    let t := ouPrecisionClock c v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-t p)*β))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let w := fun p => momScore (G p)
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    (∀ᵐ o ∂Γ, Differentiable ℝ (fun x => U x o)) →
    StronglyMeasurable wh → MemLp wh 2 μ → StronglyMeasurable f → MemLp f 2 μ →
    Measurable (Function.uncurry (fibreEnergy κhi f)) →
    (∀ᵐ p ∂ρ, ContDiff ℝ 2 (G p) ∧ StronglyMeasurable (fun z : S => M z.1 (w p z))) →
    (∀ᵐ p ∂ρ, ∀ x o, derivativeEnvelope Γ U (t p) o x) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) →
    (∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p)) →
    (∀ᵐ y : S ∂μ, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1) →
    (∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) →
    (∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : S×X =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) →
    (∀ k : Mark×I, MemLp (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2
      ((bumpLaw a χ).prod μ)) →
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o
      ∂retainedLower μ (t p)) (bumpLaw a χ) →
    Integrable (fun p => χ p*H p) ρ → Integrable (fun p => χ p*Q p) ρ →
    (∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (selectedBlock w c a v χ y.2 y.1))+
      localClockJet w c a v χ y.1 y.2 ∂μ) ≤
      (4*v^2)*((∫ y, ‖wh y‖^2 ∂μ)+4*v^2*(∫ y, ‖f y‖^2 ∂μ)) := by
  intro μ ρ t U G M f wh w H Q hUD hWh hW hFh hF hMeas hC2 hEnv hQI hw he hNorm hD hKernel
    hInt hHI0 hQi
  have hCurv := actual_clock_curvature_input ν κ κhi hc₀ hc₁ ha hv hβ₀ hβ hHi A M hWh hW hC2
  have hTop := actual_clock_position_input ν κ κhi hc₀ hc₁ ha hv hβ₀ hβ hHi A χ hχM hχ hUD
     hFh hF hMeas (hC2.mono fun _ h => h.1) hEnv hQI
  have hSplit : ∀ᵐ p ∂ρ, Integrable (fun o => ‖M o.1 (w p o)‖^2) (retainedLower μ (t p)) ∧
      Integrable (mixedEnergy (G p)) (retainedLower μ (t p)) := by
    filter_upwards [hCurv,hQI] with p hc hq
    exact ⟨hc.1.integrable_norm_pow (p:=2) (by norm_num),hq⟩
  exact actual_clock_position_price μ hc₀ hc₁ ha hv χ hχM hχ M G (hNRoot_continuous J hJ hPSD N hN)
    (∫ y, ‖wh y‖^2 ∂μ) (∫ y, ‖f y‖^2 ∂μ) (integral_nonneg (fun _ => sq_nonneg _))
    hw he hNorm hD hKernel hInt hSplit hHI0 hQi (hCurv.mono fun _ h => h.2) hTop

end
end ColdStartV13.VisitActualClockPositionPricing
