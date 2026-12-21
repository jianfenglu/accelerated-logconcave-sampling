import ColdStartV13.VisitActualPolynomialJointAdjoint
import ColdStartV13.VisitAdjointSourceCostMeasurable
import ColdStartV13.VisitAdjointSourceClockMeasurable

namespace ColdStartV13.VisitActualJointAdjointFromClock

open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_continuous)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported)
open ColdStartV13.VisitActualPolynomialJointAdjoint (actual_joint_adjoint_of_polynomial)
open ColdStartV13.VisitAdjointSourceCostMeasurable (source_adjoint_costs_measurable)
open ColdStartV13.VisitAdjointSourceClockMeasurable (source_clock_joint_measurable)
open scoped ContDiff Gradient ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

/-- Position-adjoint L² energy on the exact physical joint density, with
every integrated matrix/gradient moment discharged by primitive polynomial
caps. No spectral bound for the score multiplier is assumed here. -/
theorem actual_joint_adjoint_from_clock {W : X → ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) vol)
    (ℓ : X → X → ℝ) (hℓ : ∀ o, ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o, Integrable (fun x => exp (-(W x-ℓ o x))) vol)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) (c a v : ℝ) (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1)
    (hL : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (L p))
    (q : S → ℝ≥0∞) (hq : Measurable q)
    (A : X → ℝ) (hA : ∀ o, 0 < A o)
    (hDen : ∀ x o, q (x,o) = ENNReal.ofReal (A o * exp (-(W x-ℓ o x))))
    {b C₀ : ℝ} (hb : 0 < b) (hC₀ : 0 ≤ C₀)
    (hGaussian : ∀ᵐ z ∂Measure.prod vol vol,
      q z ≤ ENNReal.ofReal (C₀ * exp (-b*‖z‖^2)))
    [IsFiniteMeasure ((Measure.prod vol vol).withDensity q)]
    (n : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    let w := fun p => momScore (L p)
    let μ := (Measure.prod vol vol).withDensity q
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let H := hessianRoot W hW
    let M := hNRoot W hW N
    let B := fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1 +
      scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let Δ := fun z : S => ‖localDiv e (gradient W) (sourceR N (T z.2)) z.1‖^2
    (∀ o, ContDiff ℝ 2 (T o)) →
    (∀ p, ContDiff ℝ 2 (w p)) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ y : S, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1) →
    StronglyMeasurable (fun z : S => gradient (ℓ z.2) z.1) →
    (∀ z : S, let k := C*(1+‖z‖)^n
      ‖T z.2 z.1‖ ≤ k ∧ ‖H z.1‖ ≤ k ∧ ‖M z.1‖ ≤ k ∧ ‖fderiv ℝ (T z.2) z.1‖ ≤ k ∧
      ‖fderiv ℝ N z.1‖ ≤ k ∧ ‖gradient (ℓ z.2) z.1‖ ≤ k) →
    Integrable Δ μ ∧ (∫ z, Δ z ∂μ) ≤ 100*(∫ z, B z ∂μ) := by
  intro w μ e T H M B Δ hT hWS hD1 hD2 hEnv hU hGrowth
  obtain ⟨hT₀,hT₁⟩ := source_clock_joint_measurable w c a v χ hχ hWS hD1 hD2 hEnv
  obtain ⟨hS₀,hC₁,hC₂,hJ,hD,hUm,hΔ⟩ := source_adjoint_costs_measurable W hW ℓ N hN T hT H M
    (hessianRoot_continuous W hW hPSD) (hNRoot_continuous W hW hPSD N (hN.of_le (by decide)))
    hT₀ hT₁ hU
  exact actual_joint_adjoint_of_polynomial hW hPSD hZ ℓ hℓ hJoint N hN hNop L c a v χ hL
    q hq A hA hDen hb hC₀ hGaussian n hC (ae_of_all _ fun o => ⟨hT o,fun x => hEnv (x,o)⟩)
    hGrowth hS₀ hC₁ hC₂ hJ hD hUm (hΔ.norm.pow_const 2)

end
end ColdStartV13.VisitActualJointAdjointFromClock

