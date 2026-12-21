import ColdStartV13.VisitStackAuxiliaryRootPaidResidual
import ColdStartV13.VisitStackPaidRiesz

namespace ColdStartV13.VisitStackAuxiliaryOriginalRootLagEnergy
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialBareRows
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitStackAuxiliaryRootPaidResidual (rootCov)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackPaidRiesz (rootPaid)
open ColdStartV13.ImplicitRowBlockLift (projectBlock_basis)
open ColdStartV13.GibbsCurvature
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem coordinate (M : (X×X)→L[ℝ]ℝ) (k : Bool×Fin d) :
    rootPaid M k.1 k.2=M (split (basisDir k)) := by
  rcases k with ⟨b,j⟩
  cases b
  · have H : inner ℝ (rootPaid M false) (basisDir j)=M (basisDir j,0) := by
      exact toDual_symm_apply
    have hx : split (basisDir (false,j))=(basisDir j,(0:X)) := by
      simp [split,projectBlock_basis]
    rw [hx]
    simpa [basisDir,EuclideanSpace.inner_single_right] using H
  · have H : inner ℝ (rootPaid M true) (basisDir j)=M (0,basisDir j) := by
      exact toDual_symm_apply
    have hx : split (basisDir (true,j))=((0:X),basisDir j) := by
      simp [split,projectBlock_basis]
    rw [hx]
    simpa [basisDir,EuclideanSpace.inner_single_right] using H

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (θ : X→X≃ᵐX)
    (hθ : Matches C t θ) (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) (e : Fin (Total C.p C.H+1)→ℝ)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let ν := gibbs (scaledPotential C.U C.a)
    let M := mark (fun x=>(θ x).toEquiv) (rootLog ν t θ) (x,zslot C y) (rootCov C μ β e y)
    ∑ b : Bool,‖rootPaid M b‖^2=
      ∑ k : Bool×Fin d,(residual μ β e (bareScore C t x k) (scoreN C t x k) y)^2 := by
  intro ν M
  conv_lhs =>
    enter [2,b]
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun x : ℝ=>x^2) ((coordinate M (b,j)).trans
    (VisitStackAuxiliaryRootPaidResidual.actual C ht θ hθ μ hβ e x y (b,j)).symm)

end
end ColdStartV13.VisitStackAuxiliaryOriginalRootLagEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalRootLagEnergy.coordinate
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalRootLagEnergy.actual
