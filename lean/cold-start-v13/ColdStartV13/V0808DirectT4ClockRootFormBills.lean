import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitPositionAugmentedHessian

/-! Scalar measurability of the actual H and Ew bills does not need joint
measurability of the matrix square root across erased sides. -/
namespace ColdStartV13.V0808DirectT4ClockRootFormBills
open InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_budget)
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K]

theorem square_form (J : V I→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x u,0≤fderiv ℝ (fderiv ℝ J) x u u)
    (N : V I→V K→L[ℝ]V I) (x u : V I) :
    ‖hNRoot J hJ N x u‖^2 =
      fderiv ℝ (fderiv ℝ J) x u u+
        ∑ i : I,‖(fderiv ℝ N x (std i)).adjoint u‖^2 := by
  have h := hessianRoot_inner J hJ hPSD x u u
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
  rw [hNRoot_budget J hJ hPSD N x u,h]

theorem hs_form (J : V I→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x u,0≤fderiv ℝ (fderiv ℝ J) x u u)
    (N : V I→V K→L[ℝ]V I) (x : V I) (T : V I→L[ℝ]V I) :
    hsSq (std (I:=I)) ((hNRoot J hJ N x).comp T) =
      ∑ j : I, (fderiv ℝ (fderiv ℝ J) x (T (std j)) (T (std j))+
        ∑ i : I,‖(fderiv ℝ N x (std i)).adjoint (T (std j))‖^2) := by
  simp only [hsSq,comp_apply,square_form J hJ hPSD N x]

end
end ColdStartV13.V0808DirectT4ClockRootFormBills
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockRootFormBills.square_form
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockRootFormBills.hs_form
