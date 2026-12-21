import ColdStartV13.VisitPositionAdjointSource
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitSourceClockSymmetry

/-! The precise retained-clock rectangular adjoint and its canonical H_N
budget, before the separate spectral estimate for the norm times score term. -/
namespace ColdStartV13.VisitActualSelectedAdjoint
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAdjointSource (source_adjoint_gibbs_hessian_root)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_trace_budget)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitAdjointClockSymmetry (actual_selectedBlock_adjoint_eq)
open scoped ContDiff Gradient
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

theorem actual_selected_clock_fibre_adjoint {W ℓ : X → ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure X))
    (hℓ : ContDiff ℝ 2 ℓ)
    (hJoint : Integrable (fun x => exp (-(W x-ℓ x))) (volume : Measure X))
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) (c a v : ℝ) (χ : ℝ → ℝ) (o : X)
    (hL : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (L p)) :
    let w := fun p => momScore (L p)
    let μ := gibbs (W-ℓ)
    let T := selectedBlock w c a v χ o
    let e := std (I:=I)
    let R := sourceR N T
    let C := fun x => hsSq e ((hessianRoot W hW x).comp (T x))
    let J := jetCost e T
    let D := fun x => ∑ i, hsSq e ((fderiv ℝ N x (std i)).adjoint.comp (T x))
    let U := scoreCost (gradient ℓ) T
    ContDiff ℝ 2 T →
    (∀ x, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) →
    Integrable (fun x => hsSq e (T x)) μ → Integrable C μ → Integrable J μ →
    Integrable D μ → Integrable U μ →
    Integrable (fun x => ‖localDiv e (gradient W) R x‖^2) μ ∧
      (∫ x, ‖localDiv e (gradient W) R x‖^2 ∂μ) ≤
        100*(∫ x, hsSq e ((hNRoot W hW N x).comp (T x)) + J x + U x ∂μ) := by
  intro w μ T e R C J D U hT hEnv hS hC hJ hD hU
  have hTs x : (T x).adjoint = T x := by
    obtain ⟨s,b,hs,hM,hI,hDM,hb,hDom⟩ := hEnv x
    exact actual_selectedBlock_adjoint_eq L c a v χ x o hL hI
  obtain ⟨hI,hB⟩ := source_adjoint_gibbs_hessian_root hW hPSD hZ hℓ hJoint
    N T hN hT hNop hTs hS hC hJ hD hU
  refine ⟨hI, hB.trans_eq ?_⟩
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change C x + J x + D x + U x =
      hsSq (std (I:=I)) ((hNRoot W hW N x).comp (T x)) + J x + U x
    rw [hNRoot_trace_budget W hW hPSD N x (T x)]
    change C x + J x + D x + U x = C x + D x + J x + U x
    ring

end
end ColdStartV13.VisitActualSelectedAdjoint

