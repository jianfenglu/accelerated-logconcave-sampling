import ColdStartV13.VisitActualJointSelectedAdjoint
import ColdStartV13.VisitAdjointCostIntegrability
import ColdStartV13.VisitAdjointDensityMoment

namespace ColdStartV13.VisitActualPolynomialJointAdjoint

open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitActualJointSelectedAdjoint (actual_joint_clock_adjoint)
open ColdStartV13.VisitActualDensityAdjointTransport (actual_tilted_density_fibre_integrable)
open ColdStartV13.VisitAdjointDensityDisintegration (marginalDensity)
open ColdStartV13.VisitAdjointDensityMoment (pair_density_exponential_moment)
open ColdStartV13.VisitAdjointCostIntegrability (source_cost_integrability_of_growth)
open scoped ContDiff Gradient ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

theorem actual_joint_adjoint_of_polynomial {W : X → ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) vol)
    (ℓ : X → X → ℝ) (hℓ : ∀ o, ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o, Integrable (fun x => exp (-(W x-ℓ o x))) vol)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) (c a v : ℝ) (χ : ℝ → ℝ)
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
    let ν := Measure.withDensity vol (marginalDensity vol q)
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let H := hessianRoot W hW
    let M := hNRoot W hW N
    let S₀ := fun z : S => hsSq e (T z.2 z.1)
    let C₁ := fun z : S => hsSq e ((H z.1).comp (T z.2 z.1))
    let C₂ := fun z : S => hsSq e ((M z.1).comp (T z.2 z.1))
    let J := fun z : S => jetCost e (T z.2) z.1
    let D := fun z : S => ∑ i, hsSq e ((fderiv ℝ N z.1 (std i)).adjoint.comp (T z.2 z.1))
    let U := fun z : S => scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let B := fun z : S => C₂ z + J z + U z
    let Δ := fun z : S => ‖localDiv e (gradient W) (sourceR N (T z.2)) z.1‖^2
    (∀ᵐ o ∂ν, ContDiff ℝ 2 (T o) ∧
      ∀ x, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) →
    (∀ z : S, let k := C*(1+‖z‖)^n
      ‖T z.2 z.1‖ ≤ k ∧ ‖H z.1‖ ≤ k ∧ ‖M z.1‖ ≤ k ∧ ‖fderiv ℝ (T z.2) z.1‖ ≤ k ∧
      ‖fderiv ℝ N z.1‖ ≤ k ∧ ‖gradient (ℓ z.2) z.1‖ ≤ k) →
    Measurable S₀ → Measurable C₁ → Measurable C₂ → Measurable J → Measurable D → Measurable U →
    Measurable Δ →
    Integrable Δ μ ∧ (∫ z, Δ z ∂μ) ≤ 100*(∫ z, B z ∂μ) := by
  intro w μ ν e T H M S₀ C₁ C₂ J D U B Δ hF hGrowth hS₀ hC₁ hC₂ hJ hD hU hΔ
  have hμ := pair_density_exponential_moment hb hC₀ q hGaussian
  obtain ⟨hSi,hC₁i,hC₂i,hJi,hDi,hUi⟩ := source_cost_integrability_of_growth μ hμ e
    (fun z => T z.2 z.1) (fun z => H z.1) (fun z => M z.1)
    (fun z => fderiv ℝ (T z.2) z.1) (fun z => fderiv ℝ N z.1) (fun z => gradient (ℓ z.2) z.1) n hC
    hGrowth hS₀ hC₁ hC₂ hJ hD hU
  let F := fun o x => -(W x-ℓ o x)
  have hFZ o : 0 < ∫ x, exp (F o x) ∂vol := integral_exp_pos (hJoint o)
  have hFib (G : S → ℝ) (hGI : Integrable G μ) : ∀ᵐ o ∂ν,
      Integrable (fun x => G (x,o)) (gibbs (W-ℓ o)) :=
    actual_tilted_density_fibre_integrable vol vol q hq F A hA hJoint hFZ hDen G hGI
  refine actual_joint_clock_adjoint hW hPSD hZ ℓ hℓ hJoint N hN hNop L c a v χ hL q hq A hA
    hDen ?_ hΔ ((hC₂.add hJ).add hU) ((hC₂i.add hJi).add hUi)
  filter_upwards [hF, hFib S₀ hSi, hFib C₁ hC₁i, hFib J hJi, hFib D hDi, hFib U hUi]
    with o ho hS hC hJJ hDD hUU
  exact ⟨ho.1,ho.2,hS,hC,hJJ,hDD,hUU⟩

end
end ColdStartV13.VisitActualPolynomialJointAdjoint

