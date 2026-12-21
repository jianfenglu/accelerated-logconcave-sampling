import ColdStartV13.VisitPositionHessianRoot
import ColdStartV13.VisitGramGeometry
import ColdStartV13.StandardAxiomAudit

/-! No auxiliary factor in the native position adjoint application:
the actual Hessian square root and augmented H_N use the canonical PSD root. -/
namespace ColdStartV13.V0808InitialNativeAugmentedHessian
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitMatrixKlein (spectralRoot spectralRoot_square spectralRoot_adjoint)
open scoped ContDiff RealInnerProductSpace Gradient
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

def std : OrthonormalBasis I ℝ (V I) := EuclideanSpace.basisFun I ℝ

section Augmented
omit [DecidableEq I]

def hNPos (W : V I → ℝ) (N : V I → V K →L[ℝ] V I) (x : V I) :
    V I →L[ℝ] V I := hessianOp W x+
  ∑ i : I, (fderiv ℝ N x (std i)).comp (fderiv ℝ N x (std i)).adjoint

private theorem nnColumn (N : V I → V K →L[ℝ] V I) (x : V I) (i : I) (u v : V I) :
    ⟪u,((fderiv ℝ N x (std i)).comp (fderiv ℝ N x (std i)).adjoint) v⟫_ℝ =
      ⟪(fderiv ℝ N x (std i)).adjoint u,(fderiv ℝ N x (std i)).adjoint v⟫_ℝ := by
  rw [comp_apply,adjoint_inner_left]

theorem hNPos_symmetric (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (N : V I → V K →L[ℝ] V I) (x : V I) : (hNPos W N x).IsSymmetric := by
  intro u v
  change ⟪hNPos W N x u,v⟫_ℝ=⟪u,hNPos W N x v⟫_ℝ
  simp only [hNPos,add_apply,_root_.sum_apply,inner_add_left,inner_add_right,sum_inner,inner_sum,
    (hessianOp_symmetric W hW x).apply_clm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm v _,nnColumn N x i v u,nnColumn N x i u v,real_inner_comm]

theorem hNPos_form (W : V I → ℝ) (N : V I → V K →L[ℝ] V I) (x v : V I) :
    ⟪v,hNPos W N x v⟫_ℝ = fderiv ℝ (fderiv ℝ W) x v v+
      ∑ i : I, ‖(fderiv ℝ N x (std i)).adjoint v‖^2 := by
  simp only [hNPos,add_apply,_root_.sum_apply,inner_add_right,inner_sum,nnColumn,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (hessianOp W x v) v,hessianOp_inner]

theorem hNPos_psd (W : V I → ℝ)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v)
    (N : V I → V K →L[ℝ] V I) (x v : V I) : 0≤⟪v,hNPos W N x v⟫_ℝ := by
  rw [hNPos_form]
  exact add_nonneg (hPSD x v) (sum_nonneg fun _ _ => sq_nonneg _)

theorem hNPos_continuous (W : V I → ℝ) (hW : ContDiff ℝ 2 W) (N : V I → V K →L[ℝ] V I)
    (hN : ContDiff ℝ 1 N) : Continuous (hNPos W N) := by
  refine (hessianOp_continuous W hW).add (continuous_finsetSum _ fun i _ => ?_)
  have hNi : Continuous (fun x => fderiv ℝ N x (std i)) :=
    (ContinuousLinearMap.apply ℝ (V K →L[ℝ] V I) (std i)).continuous.comp (hN.continuous_fderiv one_ne_zero)
  let J : (V K →L[ℝ] V I)→L[ℝ](V I →L[ℝ] V K) :=
    adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact hNi.clm_comp (J.continuous.comp hNi)

def hNRoot (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (N : V I → V K →L[ℝ] V I) (x : V I) : V I →L[ℝ] V I :=
  spectralRoot (hNPos W N x) (hNPos_symmetric W hW N x)

theorem hNRoot_continuous (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v)
    (N : V I → V K →L[ℝ] V I) (hN : ContDiff ℝ 1 N) : Continuous (hNRoot W hW N) :=
  continuous_spectralRoot_psd (hNPos W N) (hNPos_continuous W hW N hN)
    (hNPos_symmetric W hW N) (hNPos_psd W hPSD N)

theorem hNRoot_budget (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v)
    (N : V I → V K →L[ℝ] V I) (x v : V I) :
    ‖hNRoot W hW N x v‖^2 = ‖hessianRoot W hW x v‖^2+
      ∑ i : I, ‖(fderiv ℝ N x (std i)).adjoint v‖^2 := by
  let A := hNRoot W hW N x
  have hAdj : A.adjoint = A := spectralRoot_adjoint _ _
  have hSq : A.comp A = hNPos W N x := spectralRoot_square _ _ (hNPos_psd W hPSD N x)
  have hForm : ‖A v‖^2 = ⟪v,hNPos W N x v⟫_ℝ := by
    rw [←real_inner_self_eq_norm_sq,←adjoint_inner_right,hAdj]
    change ⟪v,(A.comp A) v⟫_ℝ = _
    rw [hSq]
  change ‖A v‖^2 = _
  rw [hForm,hNPos_form,←hessianRoot_inner W hW hPSD,
    hessianRoot_adjoint,real_inner_self_eq_norm_sq]

end Augmented
end
end ColdStartV13.V0808InitialNativeAugmentedHessian

namespace ColdStartV13.V0808InitialNativeAugmentedHessian
open Finset InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Op" => X→L[ℝ]X

theorem directional (N : X→Op) (v x u : X) (hN : DifferentiableAt ℝ N x) :
    fderiv ℝ (fun y=>(N y).adjoint v) x u=(fderiv ℝ N x u).adjoint v := by
  let A : Op→L[ℝ]Op := adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (ContinuousLinearMap.apply ℝ X v).comp A
  have hs : HasFDerivAt (C ∘ N) (C.comp (fderiv ℝ N x)) x :=
    C.hasFDerivAt.comp x hN.hasFDerivAt
  exact DFunLike.congr_fun hs.fderiv u

theorem form (J : X→ℝ) (N : X→Op) (x v : X) (hN : DifferentiableAt ℝ N x) :
    ⟪v,hNPos J N x v⟫_ℝ=fderiv ℝ (fderiv ℝ J) x v v+
      hsSq (std (I:=I)) (fderiv ℝ (fun y=>(N y).adjoint v) x) := by
  rw [hNPos_form]
  unfold hsSq
  simp only [directional N v x _ hN]

theorem square (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x v,0≤fderiv ℝ (fderiv ℝ J) x v v)
    (N : X→Op) (x v : X) (hN : DifferentiableAt ℝ N x) :
    ‖hNRoot J hJ N x v‖^2=‖hessianRoot J hJ x v‖^2+
      hsSq (std (I:=I)) (fderiv ℝ (fun y=>(N y).adjoint v) x) := by
  rw [hNRoot_budget J hJ hPSD]
  unfold hsSq
  simp only [directional N v x _ hN]

#print axioms directional
#print axioms form
#print axioms square
end
end ColdStartV13.V0808InitialNativeAugmentedHessian

#assert_standard_axioms ColdStartV13.V0808InitialNativeAugmentedHessian.hNRoot_budget
#assert_standard_axioms ColdStartV13.V0808InitialNativeAugmentedHessian.hNRoot_continuous
#assert_standard_axioms ColdStartV13.V0808InitialNativeAugmentedHessian.square
