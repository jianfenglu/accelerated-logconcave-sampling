import ColdStartV13.VisitMomentumCutoff
import ColdStartV13.VisitRidgeRowEnergy
import ColdStartV13.VisitMatrixCoordinates

/-! The true noncompact Bochner form applied to a vector score test.
This is the unimproved diagonal cost whose shift supplies the
Cauchy–Schwarz budget for the signed Appendix B remainder. -/
namespace ColdStartV13.VisitMomentumVectorForm
open MeasureTheory Real Finset InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumCutoff
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.GaussianHilbertSchmidt
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def vectorJetSquare (D : V I →L[ℝ] V I) : ℝ := ∑ j, ‖D (basisDir j)‖^2

set_option maxHeartbeats 180000 in
theorem vector_momentum_bochner (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (F : V I → V I) (hF : ContDiff ℝ 2 F)
    (hQ : Integrable (fun x => ⟪F x,toOperator (qCoordinates W x) (F x)⟫) (gibbs W))
    (hN : Integrable (fun x => ‖F x‖^2) (gibbs W))
    (hD : Integrable (fun x => vectorJetSquare (fderiv ℝ F x)) (gibbs W)) :
    (∫ x, ⟪F x,toOperator (qCoordinates W x) (F x)⟫ ∂gibbs W) ≤
      (∫ x, ‖F x‖^2 ∂gibbs W)+(∫ x, vectorJetSquare (fderiv ℝ F x) ∂gibbs W) := by
  let R := fun (_ : Unit) (i : I) (x : V I) => F x i
  let e := EuclideanSpace.basisFun I ℝ
  have hR (k : Unit) (i : I) : ContDiff ℝ 2 (R k i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hF
  have hQ' : momentumQTest W R = fun x => ⟪F x,toOperator (qCoordinates W x) (F x)⟫ := by
    funext x
    unfold momentumQTest R
    rw [PiLp.inner_apply]
    simp only [Fintype.sum_unique,Real.inner_apply,toOperator_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rfl
  have hN' : rowSquare R = fun x => ‖F x‖^2 := by
    funext x
    simp [rowSquare,R,EuclideanSpace.real_norm_sq_eq]
  have hD' : rowDerivSquare R = fun x => vectorJetSquare (fderiv ℝ F x) := by
    funext x
    unfold rowDerivSquare vectorJetSquare
    have hE (i j : I) :
        partialD j (R () i) x = (fderiv ℝ F x (e j)) i := by
      unfold partialD
      change fderiv ℝ ((EuclideanSpace.proj i) ∘ F) x (basisDir j) = _
      have h := ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp x
        (hF.differentiable (by decide) x).hasFDerivAt).fderiv
      rw [h,comp_apply,EuclideanSpace.basisFun_apply]
      rfl
    simp_rw [Fintype.sum_unique,hE,EuclideanSpace.real_norm_sq_eq,
      show ∀ j, e j = basisDir j from EuclideanSpace.basisFun_apply I ℝ]
    exact Finset.sum_comm
  simpa only [hQ',hN',hD'] using conditional_momentum_form_noncompact W hW hZ R hR
    (hQ'.symm ▸ hQ) (hN'.symm ▸ hN) (hD'.symm ▸ hD)

end
end ColdStartV13.VisitMomentumVectorForm

open ColdStartV13.VisitMomentumVectorForm
#print axioms vector_momentum_bochner
