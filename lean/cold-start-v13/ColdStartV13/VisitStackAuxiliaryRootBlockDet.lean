import ColdStartV13.VisitStackAuxiliaryLayerDetAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.Determinant

namespace ColdStartV13.VisitStackAuxiliaryRootBlockDet
open ContinuousLinearMap
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The derivative of a root-only family may translate its second
coordinate by a function of the first; that derivative does not
alter the root fibre determinant. No invertibility of D is needed. -/
theorem blocks (B D : X→L[ℝ]X) :
    (((fst ℝ X X).prod (B.comp (fst ℝ X X)+D.comp (snd ℝ X X))).det)=D.det := by
  let P := (inl ℝ X X).comp (fst ℝ X X)
  let U := ((inr ℝ X X).comp B).comp (fst ℝ X X)
  let S := ContinuousLinearMap.id ℝ (X×X)+U
  let T := (fst ℝ X X).prod (D.comp (snd ℝ X X))
  have h₀ : P.toLinearMap*U.toLinearMap=0 := by
    apply LinearMap.ext
    intro x
    rfl
  have h₁ : U.toLinearMap*P.toLinearMap=U.toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hdet : S.det=1 := by
    change LinearMap.det (1+U.toLinearMap)=1
    rw [←h₁]
    exact VisitStackAuxiliaryLayerDetAlgebra.one_add_of_switched_zero _ _ h₀
  have hf : ((fst ℝ X X).prod (B.comp (fst ℝ X X)+D.comp (snd ℝ X X)))=S.comp T := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · simp [S,T,U]
    · simp [S,T,U,add_comm]
  rw [hf]
  change LinearMap.det (S.toLinearMap*T.toLinearMap)=LinearMap.det D.toLinearMap
  rw [map_mul,show LinearMap.det S.toLinearMap=1 from hdet,one_mul]
  change LinearMap.det ((LinearMap.id : X→ₗ[ℝ]X).prodMap D.toLinearMap)=_
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]

/-- Derivative determinant of the actual root map with fixed X, via the
two genuine partials of its selected smooth inverse family. -/
theorem actual (f : X×X→X) (y : X×X) (h : DifferentiableAt ℝ f y) :
    (fderiv ℝ (fun z : X×X=>(z.1,f z)) y).det=
      (fderiv ℝ (fun w=>f (y.1,w)) y.2).det := by
  let L := fderiv ℝ f y
  let B := L.comp (inl ℝ X X)
  let D := L.comp (inr ℝ X X)
  have hD : fderiv ℝ (fun w=>f (y.1,w)) y.2=D := by
    have h₀ : HasFDerivAt (fun w : X=>(y.1,w)) (inr ℝ X X) y.2 := by
      exact hasFDerivAt_prodMk_right y.1 y.2
    exact (h.hasFDerivAt.comp y.2 h₀).fderiv
  have hL : L=B.comp (fst ℝ X X)+D.comp (snd ℝ X X) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v=(v.1,0)+(0,v.2) := by simp
    change L v=L (v.1,0)+L (0,v.2)
    rw [←map_add,←hv]
  rw [hD,((hasFDerivAt_fst (p:=y)).prodMk h.hasFDerivAt).fderiv]
  change ((fst ℝ X X).prod L).det=D.det
  rw [hL]
  exact blocks B D

end
end ColdStartV13.VisitStackAuxiliaryRootBlockDet
#print axioms ColdStartV13.VisitStackAuxiliaryRootBlockDet.blocks
#print axioms ColdStartV13.VisitStackAuxiliaryRootBlockDet.actual
