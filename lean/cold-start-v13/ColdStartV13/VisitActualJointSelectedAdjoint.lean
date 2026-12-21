import ColdStartV13.VisitActualSelectedAdjoint
import ColdStartV13.VisitActualDensityAdjointTransport

namespace ColdStartV13.VisitActualJointSelectedAdjoint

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
open ColdStartV13.VisitActualSelectedAdjoint (actual_selected_clock_fibre_adjoint)
open ColdStartV13.VisitActualDensityAdjointTransport (actual_tilted_density_energy)
open ColdStartV13.VisitAdjointDensityDisintegration (marginalDensity)
open scoped ContDiff Gradient ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

/-- Exact Appendix B source adjoint, with the original physical density
and the canonical augmented Hessian square root. The score-weighted
operator norm remains on the right, for the subsequent spectral test. -/
theorem actual_joint_clock_adjoint {W : X → ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) vol)
    (ℓ : X → X → ℝ) (hℓ : ∀ o, ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o, Integrable (fun x => exp (-(W x-ℓ o x))) vol)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) (c a v : ℝ) (χ : ℝ → ℝ)
    (hL : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (L p))
    (q : S → ℝ≥0∞) (hq : Measurable q)
    (A : X → ℝ) (hA : ∀ o, 0 < A o)
    (hDen : ∀ x o, q (x,o) = ENNReal.ofReal (A o * exp (-(W x-ℓ o x)))) :
    let w := fun p => momScore (L p)
    let μ := (Measure.prod vol vol).withDensity q
    let ν := Measure.withDensity vol (marginalDensity vol q)
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let C := fun o x => hsSq e ((hessianRoot W hW x).comp (T o x))
    let J := fun o => jetCost e (T o)
    let D := fun o x => ∑ i, hsSq e ((fderiv ℝ N x (std i)).adjoint.comp (T o x))
    let U := fun o => scoreCost (gradient (ℓ o)) (T o)
    let B := fun z : S => hsSq e ((hNRoot W hW N z.1).comp (T z.2 z.1)) +
      J z.2 z.1 + U z.2 z.1
    let Δ := fun z : S => ‖localDiv e (gradient W) (sourceR N (T z.2)) z.1‖^2
    (∀ᵐ o ∂ν,
      ContDiff ℝ 2 (T o) ∧
      (∀ x, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) ∧
      Integrable (fun x => hsSq e (T o x)) (gibbs (W-ℓ o)) ∧
      Integrable (C o) (gibbs (W-ℓ o)) ∧ Integrable (J o) (gibbs (W-ℓ o)) ∧
      Integrable (D o) (gibbs (W-ℓ o)) ∧ Integrable (U o) (gibbs (W-ℓ o))) →
    Measurable Δ → Measurable B → Integrable B μ →
    Integrable Δ μ ∧ (∫ z, Δ z ∂μ) ≤ 100*(∫ z, B z ∂μ) := by
  intro w μ ν e T C J D U B Δ hF hΔm hBm hBI
  let F := fun o x => -(W x-ℓ o x)
  have hFZ o : 0 < ∫ x, exp (F o x) ∂vol := integral_exp_pos (hJoint o)
  have hBound := actual_tilted_density_energy vol vol q hq F A hA hJoint hFZ hDen
    Δ (fun z => 100*B z) hΔm (fun _ => sq_nonneg _) (measurable_const.mul hBm)
    (hBI.const_mul 100) (by
      filter_upwards [hF] with o ho
      obtain ⟨hT,hEnv,hS,hC,hJ,hD,hU⟩ := ho
      obtain ⟨hI,hPrice⟩ := actual_selected_clock_fibre_adjoint hW hPSD hZ
        (hℓ o) (hJoint o) N hN hNop L c a v χ o hL hT hEnv hS hC hJ hD hU
      refine ⟨hI,?_⟩
      rw [integral_const_mul]
      exact hPrice)
  rw [integral_const_mul] at hBound
  exact hBound

end
end ColdStartV13.VisitActualJointSelectedAdjoint

