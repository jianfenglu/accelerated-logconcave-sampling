import ColdStartV13.ClockAxisEndpoint
import ColdStartV13.ImplicitRowLinearSplit

/-! Exact finite-matrix read of a genuine terminal horizontal
Jacobian inverse, from the two inverse equalities of the flow. -/
namespace ColdStartV13.ClockAxisInverseMatrix
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ClockProductRows ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockAxisEndpoint
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.GainAxisNativeJacobian
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose from ColdStartV13.ImplicitRowTensorSlots
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

def ofOp (F : W→W→L[ℝ]W) : Mat ι := fun i j w=> (F w (basisDir j)) i

theorem ofOp_smooth (F : W→W→L[ℝ]W) (hF : ContDiff ℝ ∞ F) : Smooth (ofOp F) :=
  fun i j => by
    change ContDiff ℝ ∞ ((EuclideanSpace.proj i : W→L[ℝ]ℝ) ∘ fun w=>F w (basisDir j))
    exact (EuclideanSpace.proj i : W→L[ℝ]ℝ).contDiff.comp
      (hF.clm_apply contDiff_const)

private def zeroWordsEquiv : ((Fin 0→ι)×ι) ≃ ι where
  toFun := Prod.snd
  invFun k := (Fin.elim0,k)
  left_inv _k := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

theorem ofOp_zeroth (ρ : ℝ) (w : W) (F : W→W→L[ℝ]W) {c : ℝ} (h : ‖F w‖≤c) :
    Both (jetMatrix ρ w (ofOp F) 0) c := by
  have hF := linearMatrix_splitBound (F w)
  have hT := ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hF
  constructor
  · have H := splitBound_reindex hF (zeroWordsEquiv (ι:=ι)) (Equiv.refl ι)
    exact fun x y => (H x y).trans (by gcongr)
  · have H := splitBound_reindex hT (zeroWordsEquiv (ι:=ι)) (Equiv.refl ι)
    exact fun x y => (H x y).trans (by gcongr)

theorem ofOp_mul (P Q : W→W→L[ℝ]W) :
    matProduct (ofOp P) (ofOp Q) = ofOp (fun w=>(P w).comp (Q w)) := by
  funext i j w
  unfold matProduct contracted ofOp
  change (∑ k,(P w (basisDir k)) i*(Q w (basisDir j)) k) =
    ((P w) ((Q w) (basisDir j))) i
  conv_rhs => rw [← ColdStartV13.ImplicitRowStarCML.basisDir_sum ((Q w) (basisDir j))]
  let π : W→L[ℝ]ℝ := EuclideanSpace.proj i
  change _ = π ((P w) (∑ k, (Q w (basisDir j)) k • basisDir k))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,map_smul,smul_eq_mul]
  change _ = (Q w (basisDir j)) k*(P w (basisDir k)) i
  exact mul_comm _ _

/-- The matrix read of the inverse of the actual terminal A map.
Both compositions are differentiated from the corresponding
equivalence equality; no coordinate diagonalization. -/
theorem actual_inverse_pair (φ : W≃W) (hφ : ContDiff ℝ ∞ φ) (hI : ContDiff ℝ ∞ φ.symm)
    (G : W→W→W) (x : W) (hEq : ∀ w, φ w=G x w) :
    let A := jacMat G (some ()) x
    let B := ofOp (fun w=>fderiv ℝ φ.symm (φ w))
    Smooth B ∧ matProduct A B=ClockMatrixInverse.Id ∧ matProduct B A=ClockMatrixInverse.Id := by
  intro A B
  let P := fun w=>fderiv ℝ φ w
  let Q := fun w=>fderiv ℝ φ.symm (φ w)
  have hA : A = ofOp P := by
    unfold A jacMat nativeJac ofOp P
    rw [← funext hEq]
  have hQ : ContDiff ℝ ∞ Q := (hI.fderiv_right (m:=∞) (by simp)).comp hφ
  have h₁ (w : W) : (P w).comp (Q w)=ContinuousLinearMap.id ℝ W := by
    have h' := (hI.differentiable (by simp) (φ w)).hasFDerivAt
    have hh := (hφ.differentiable (by simp) (φ.symm (φ w))).hasFDerivAt.comp (φ w) h'
    have hw : (⇑φ ∘ ⇑φ.symm) = id := funext φ.apply_symm_apply
    rw [hw,Equiv.symm_apply_apply] at hh
    have hD := hh.fderiv
    rw [fderiv_id] at hD
    exact hD.symm
  have h₂ (w : W) : (Q w).comp (P w)=ContinuousLinearMap.id ℝ W := by
    have hh := ((hI.differentiable (by simp) (φ w)).hasFDerivAt.comp w
      (hφ.differentiable (by simp) w).hasFDerivAt).fderiv
    have hw : (⇑φ.symm ∘ ⇑φ) = id := funext φ.symm_apply_apply
    rw [hw,fderiv_id] at hh
    exact hh.symm
  refine ⟨ofOp_smooth Q hQ,?_,?_⟩
  · rw [hA,show B=ofOp Q from rfl, ofOp_mul]
    funext i j w
    change ((P w).comp (Q w) (basisDir j)) i = _
    rw [h₁]
    by_cases h : i=j <;> simp [ClockMatrixInverse.Id,basisDir,EuclideanSpace.single,h]
  · rw [hA,show B=ofOp Q from rfl, ofOp_mul]
    funext i j w
    change ((Q w).comp (P w) (basisDir j)) i = _
    rw [h₂]
    by_cases h : i=j <;> simp [ClockMatrixInverse.Id,basisDir,EuclideanSpace.single,h]

end
end ColdStartV13.ClockAxisInverseMatrix
#print axioms ColdStartV13.ClockAxisInverseMatrix.actual_inverse_pair
