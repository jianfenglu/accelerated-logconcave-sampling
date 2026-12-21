import ColdStartV13.VisitPositionAugmentedHessian

/-! The exact native augmented Hessian of the conditional multiplier.
The sum over its directional adjoints is the Hilbert-Schmidt square of
the derivative already priced by the initial inverse-root bank. -/
namespace ColdStartV13.VisitGainTimeAugmentedDerivative
open Finset InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos hNPos_form hNRoot hNRoot_budget)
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
end ColdStartV13.VisitGainTimeAugmentedDerivative
