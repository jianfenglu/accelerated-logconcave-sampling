import ColdStartV13.VisitStackAuxiliaryLayerDerivative
import ColdStartV13.VisitStackAuxiliaryLayerDetAlgebra

namespace ColdStartV13.VisitStackAuxiliaryLayerDeterminant
open ContinuousLinearMap
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitStackAuxiliaryLayerDerivative
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {I S B Z : Type*} [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "V" => Bank S I B
local notation "E" => Module.End ℝ V

def diagonal (L : I→B→L[ℝ]B) : E :=
  LinearMap.prodMap LinearMap.id (LinearMap.pi fun i=>(L i).toLinearMap.comp (LinearMap.proj i))

omit [Fintype I] [FiniteDimensional ℝ S] [FiniteDimensional ℝ B] in
theorem diagonal_apply (L : I→B→L[ℝ]B) (x : V) :
    diagonal L x=(x.1,fun i=>L i (x.2 i)) := rfl

/-- Exact derivative determinant of the physical simultaneous layer;
changes of its raw ancestor centres do not enter the determinant. -/
theorem actual (lvl : I→ℕ) (c : I→V→Z) (f : I→Z→B≃B) (k : ℕ)
    (hc : ∀i,ContDiff ℝ 3 (c i))
    (hf : ∀i,ContDiff ℝ 3 (fun a : Z×B=>f i a.1 a.2))
    (hi : ∀i,ContDiff ℝ 3 (fun a : Z×B=>(f i a.1).symm a.2)) (x : V) :
    (fderiv ℝ (layer lvl c f k) x).det=
      ∏i,if lvl i=k then (fderiv ℝ (f i (c i (earlier lvl k x))) (x.2 i)).det else 1 := by
  let z := earlier lvl k x
  let P : E := (previous lvl k).toLinearMap
  let J : E := (fderiv ℝ (layer lvl c f k) x).toLinearMap
  let L (i : I) : B→L[ℝ]B :=
    if lvl i=k then fderiv ℝ (f i (c i z)) (x.2 i) else ContinuousLinearMap.id ℝ B
  let R (i : I) : B→L[ℝ]B := if lvl i=k then
    fderiv ℝ (f i (c i z)).symm (f i (c i z) (x.2 i)) else ContinuousLinearMap.id ℝ B
  let D : E := diagonal L
  let Di : E := diagonal R
  let A : E := J-D
  let g (i : I) (v : V) := fderiv ℝ (fun w=>f i w (x.2 i)) (c i z) (fderiv ℝ (c i) z (P v))
  have hOr (v : V) : A v=(0,fun i=>if lvl i=k then g i v else 0) := by
    have h := VisitStackAuxiliaryLayerDerivative.actual lvl c (fun i w=>f i w) k hc hf x v
    change J v=(v.1,fun i=>if lvl i=k then fderiv ℝ (f i (c i z)) (x.2 i) (v.2 i)+g i v else v.2 i) at h
    change J v - D v=_
    rw [h,diagonal_apply L]
    apply Prod.ext
    · exact sub_self _
    · funext i
      by_cases he : lvl i=k
      · simp [L,he]
      · simp [L,he]
  have hP (v : V) : P (P v)= P v :=
    congrArg (fun F : V→L[ℝ]V=>F v) (previous_idem lvl k)
  have hIn : A*P=A := by
    apply LinearMap.ext
    intro v
    change A (P v)=A v
    rw [hOr,hOr]
    simp only [g,hP]
  have hInvLocal (i : I) (v : B) : L i (R i v)=v := by
    by_cases he : lvl i=k
    · let F := f i (c i z)
      let b := x.2 i
      have hF : Differentiable ℝ F :=
        ((hf i).comp ((contDiff_const (c:=c i z)).prodMk contDiff_id)).differentiable (by decide)
      have hFi : Differentiable ℝ F.symm :=
        ((hi i).comp ((contDiff_const (c:=c i z)).prodMk contDiff_id)).differentiable (by decide)
      have hf' := fderiv_comp (F b) (hF (F.symm (F b))) (hFi (F b))
      rw [F.symm_apply_apply,show (⇑F ∘ ⇑F.symm)=id from funext F.apply_symm_apply,fderiv_id] at hf'
      simp only [L,R,he,ite_true]
      exact (congrArg (fun M : B→L[ℝ]B=>M v) hf').symm
    · simp [L,R,he]
  have hInv : D*Di=1 := by
    apply LinearMap.ext
    intro v
    change diagonal L (diagonal R v)=v
    rw [diagonal_apply R,diagonal_apply L]
    apply Prod.ext
    · rfl
    · funext i
      exact hInvLocal i (v.2 i)
  have hOut : P*(Di*A)=0 := by
    apply LinearMap.ext
    intro v
    change previous lvl k (Di (A v))=0
    rw [hOr,diagonal_apply R,previous_apply]
    apply Prod.ext
    · rfl
    · funext i
      by_cases he : lvl i<k
      · simp [earlier,he,he.ne]
      · simp [earlier,he]
  have h := VisitStackAuxiliaryLayerDetAlgebra.layer D Di A P hInv hIn hOut
  have hJ : D+A=J := by dsimp [A]; abel
  rw [hJ] at h
  change LinearMap.det J=_
  rw [h]
  change LinearMap.det ((LinearMap.id : S→ₗ[ℝ]S).prodMap
    (LinearMap.pi fun i=>(L i).toLinearMap.comp (LinearMap.proj i)))=_
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul,LinearMap.det_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases he : lvl i=k
  · rw [ite_eq_left he]
    have hL : L i=fderiv ℝ (f i (c i z)) (x.2 i) := ite_eq_left he
    rw [hL]
  · rw [ite_eq_right he]
    have hL : L i=ContinuousLinearMap.id ℝ B := ite_eq_right he
    rw [hL]
    exact LinearMap.det_id
end
end ColdStartV13.VisitStackAuxiliaryLayerDeterminant
#print axioms ColdStartV13.VisitStackAuxiliaryLayerDeterminant.actual
