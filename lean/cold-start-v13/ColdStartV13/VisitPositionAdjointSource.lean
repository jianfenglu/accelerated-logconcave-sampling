import ColdStartV13.VisitPositionHessianRoot
import ColdStartV13.VisitRectangularPositionAdjoint

/-! No auxiliary factor in the native position adjoint application:
the actual Hessian square root and augmented H_N use the canonical PSD root. -/
namespace ColdStartV13.VisitPositionAdjointSource
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR source_rectangular_fibre_priced)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitMatrixKlein (spectralRoot spectralRoot_square spectralRoot_adjoint)
open private starL from ColdStartV13.VisitActualGramField
open scoped ContDiff RealInnerProductSpace Gradient
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- Source spatial fibre specialized to the genuine positive Hessian
square root of J, including zero eigenvalues and rectangular N. -/
theorem source_adjoint_gibbs_hessian_root {W ℓ : V I → ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (hℓ : ContDiff ℝ 2 ℓ)
    (hJoint : Integrable (fun x => Real.exp (-(W x-ℓ x))) (volume : Measure (V I)))
    (N : V I → V K →L[ℝ] V I) (T : ColdStartV13.VisitActualMatrixAdjoint.Field I) (hN : ContDiff ℝ 2 N) (hT : ContDiff ℝ 2 T)
    (hNop : ∀ x, ‖N x‖≤1) (hTs : ∀ x, (T x).adjoint=T x) :
    let μ := gibbs (W-ℓ)
    let H := hessianRoot W hW
    let e := std (I:=I)
    let R := sourceR N T
    let C := fun x => hsSq e ((H x).comp (T x))
    let J := jetCost e T
    let L := fun x => ∑ i, hsSq e ((fderiv ℝ N x (std i)).adjoint.comp (T x))
    let U := scoreCost (gradient ℓ) T
    Integrable (fun x => hsSq e (T x)) μ → Integrable C μ → Integrable J μ →
    Integrable L μ → Integrable U μ →
    Integrable (fun x => ‖localDiv e (gradient W) R x‖^2) μ ∧
      (∫ x, ‖localDiv e (gradient W) R x‖^2 ∂μ) ≤
        100*(∫ x, C x+J x+L x+U x ∂μ) := by
  apply source_rectangular_fibre_priced hW hZ hℓ hJoint (hessianRoot W hW)
    (hessianRoot_continuous W hW hPSD) _ N T hN hT hNop (hessianRoot_adjoint W hW) hTs
  intro x i j
  simpa only [std_eq] using hessianRoot_partialD W hW hPSD x i j



end
end ColdStartV13.VisitPositionAdjointSource
