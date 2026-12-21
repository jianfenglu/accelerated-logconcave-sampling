import ColdStartV13.VisitInitialRawMarkDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace ColdStartV13.VisitInitialSourceQSymmetry
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitActualPhaseMomentumL2
open private gain_data from ColdStartV13.VisitFullMomentumHeatScore
open scoped ContDiff BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def scaledHessian (f : X→ℝ) (a : ℝ) (x : X) : X→L[ℝ]X :=
  a • fderiv ℝ (fun y=>(toDual ℝ X).symm (a • fderiv ℝ f y)) x

theorem scaledHessian_inner (f : X→ℝ) (hf : ContDiff ℝ 2 f) (a : ℝ) (x v w : X) :
    ⟪scaledHessian f a x v,w⟫_ℝ = a^2 * fderiv ℝ (fderiv ℝ f) x v w := by
  let R := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S := a • R
  have hD := (hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have hEq : (fun y=>(toDual ℝ X).symm (a • fderiv ℝ f y))=S ∘ fderiv ℝ f := by
    funext y
    change R (a • fderiv ℝ f y)=a • R (fderiv ℝ f y)
    exact R.map_smul a _
  rw [scaledHessian,hEq,fderiv_comp _ S.differentiableAt hD,S.fderiv]
  change ⟪a • (a • R (fderiv ℝ (fderiv ℝ f) x v)),w⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_left]
  have hr : ⟪R (fderiv ℝ (fderiv ℝ f) x v),w⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) x v w :=
    congrArg (fun g : X→L[ℝ]ℝ=>g w) ((toDual ℝ X).apply_symm_apply _)
  rw [hr]
  ring

/-- Symmetry of the physical Q, proved at every x using the genuine
normalized conditional heat likelihood on that side. No assertion
about quantitative scores or moments per conditional side is needed. -/
theorem sourceQ_symmetric (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {p : ℝ} (hp : 0<p) (x : X×X) (v w : X) :
    ⟪sourceQ Λ p x v,w⟫_ℝ=⟪sourceQ Λ p x w,v⟫_ℝ := by
  obtain ⟨_,hβ,_⟩ := gain_data (p:=p) hp
  let f := ell (Λ.condKernel x.1) (precisionGain p)
  have hF : ContDiff ℝ 2 f := ell_contDiff (Λ.condKernel x.1) hβ
  change ⟪scaledHessian f (precisionGain p)⁻¹ x.2 v,w⟫_ℝ =
    ⟪scaledHessian f (precisionGain p)⁻¹ x.2 w,v⟫_ℝ
  rw [scaledHessian_inner f hF,scaledHessian_inner f hF]
  exact congrArg (fun z : ℝ=>(precisionGain p)⁻¹^2*z)
    (hF.contDiffAt.isSymmSndFDerivAt (by simp) v w)


local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ
local notation "Op" => (X→L[ℝ]X)

def coordinate (T : Op) : Matrix (Fin d) (Fin d) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  LinearMap.toMatrix b b T.toLinearMap

theorem coordinate_inner (J : Op) (i j : Fin d) :
    coordinate J i j = ⟪e i,J (e j)⟫_ℝ := by
  unfold coordinate
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
  rfl

theorem coordinate_comp (J K : Op) :
    coordinate (J.comp K)=coordinate J*coordinate K := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  exact LinearMap.toMatrix_comp b b b J.toLinearMap K.toLinearMap

/-- Tie the physical contraction to the exact previously checked
matrix polynomial test; sourceQ symmetry is essential in this step. -/
theorem contraction_frob (J K : Op)
    (hJ : ∀ v w : X,⟪J v,w⟫_ℝ=⟪J w,v⟫_ℝ) :
    (∑ i : Fin d,⟪e i,J (K (e i))⟫_ℝ)=test (coordinate J) (coordinate K) := by
  have hs (i j : Fin d) : coordinate J i j=coordinate J j i := by
    simp only [coordinate_inner]
    calc
      _ = ⟪J (e j),e i⟫_ℝ := real_inner_comm _ _
      _ = ⟪J (e i),e j⟫_ℝ := hJ _ _
      _ = _ := real_inner_comm _ _
  have hD (i : Fin d) : ⟪e i,J (K (e i))⟫_ℝ=coordinate (J.comp K) i i :=
    (coordinate_inner (J.comp K) i i).symm
  simp_rw [hD,coordinate_comp,Matrix.mul_apply]
  unfold test
  calc
    _ = ∑ i : Fin d,∑ j : Fin d, coordinate J j i*coordinate K j i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hs i j]
    _ = _ := Finset.sum_comm

theorem actual_contraction_frob (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] {p : ℝ}
    (hp : 0<p) (x : X×X) (K : Op) :
    (∑ i : Fin d,⟪e i,sourceQ Λ p x (K (e i))⟫_ℝ)=
      test (coordinate (sourceQ Λ p x)) (coordinate K) :=
  contraction_frob _ _ (sourceQ_symmetric Λ hp x)

#print axioms actual_contraction_frob
#print axioms scaledHessian_inner
#print axioms sourceQ_symmetric
end
end ColdStartV13.VisitInitialSourceQSymmetry
