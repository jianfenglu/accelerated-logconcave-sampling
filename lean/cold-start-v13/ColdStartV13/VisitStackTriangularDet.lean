import ColdStartV13.VisitStackNativeFibreChart
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ColdStartV13.VisitStackTriangularDet
open ContinuousLinearMap Module
open ColdStartV13.VisitTriangularTrace
noncomputable section
variable {S X B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def triangular (A : S→L[ℝ]S) (E : S→L[ℝ]B) (D : B→L[ℝ]B) : (S×B)→L[ℝ](S×B) :=
  (A.comp (ContinuousLinearMap.fst ℝ S B)).prod
    ((E.comp (ContinuousLinearMap.fst ℝ S B))+(D.comp (ContinuousLinearMap.snd ℝ S B)))

/-- Finite-dimensional determinant of the literal lower triangular
continuous operator, independent of the choice of norm and basis. -/
theorem triangular_det (A : S→L[ℝ]S) (E : S→L[ℝ]B) (D : B→L[ℝ]B) :
    (triangular A E D).det=A.det*D.det := by
  let u := finBasis ℝ S
  let v := finBasis ℝ B
  let b := u.prod v
  have hm : LinearMap.toMatrix b b (triangular A E D).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix u u A.toLinearMap) 0
        (LinearMap.toMatrix u v E.toLinearMap) (LinearMap.toMatrix v v D.toLinearMap) := by
    ext (i|i) (j|j) <;> simp [b,LinearMap.toMatrix_apply,triangular]
  change LinearMap.det (triangular A E D).toLinearMap =
    LinearMap.det A.toLinearMap*LinearMap.det D.toLinearMap
  rw [← LinearMap.det_toMatrix b,hm,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ B] in
private theorem pair_deriv (g : S→S) (c : S→X) (F : X×B→B) (y : S×B)
    (hg : DifferentiableAt ℝ g y.1) (hc : DifferentiableAt ℝ c y.1)
    (hF : DifferentiableAt ℝ F (c y.1,y.2)) :
    fderiv ℝ (fun z : S×B=>(g z.1,F (c z.1,z.2))) y =
      triangular (fderiv ℝ g y.1)
        (((fderiv ℝ F (c y.1,y.2)).comp (ContinuousLinearMap.inl ℝ X B)).comp (fderiv ℝ c y.1))
        (fderiv ℝ (fun z=>F (c y.1,z)) y.2) := by
  let Q := fderiv ℝ F (c y.1,y.2)
  let C := fderiv ℝ c y.1
  let U := ContinuousLinearMap.fst ℝ S B
  let V := ContinuousLinearMap.snd ℝ S B
  have hc' : HasFDerivAt (fun z : S×B=>(c z.1,z.2)) ((C.comp U).prod V) y :=
    (hc.hasFDerivAt.comp y (hasFDerivAt_fst (p:=y))).prodMk (hasFDerivAt_snd (p:=y))
  have h1 : HasFDerivAt (fun z : S×B=>(g z.1,F (c z.1,z.2)))
      (((fderiv ℝ g y.1).comp U).prod (Q.comp ((C.comp U).prod V))) y :=
    (hg.hasFDerivAt.comp y (hasFDerivAt_fst (p:=y))).prodMk (hF.hasFDerivAt.comp y hc')
  have h2 : fderiv ℝ (fun z=>F (c y.1,z)) y.2=Q.comp (ContinuousLinearMap.inr ℝ X B) := by
    exact (hF.hasFDerivAt.comp y.2
      ((hasFDerivAt_const (x:=y.2) (c y.1)).prodMk (hasFDerivAt_id y.2))).fderiv.trans
        (by ext u; rfl)
  rw [h1.fderiv,h2]
  apply ContinuousLinearMap.ext
  intro z
  change ((fderiv ℝ g y.1) z.1,Q (C z.1,z.2))=
    ((fderiv ℝ g y.1) z.1,Q (C z.1,0)+Q (0,z.2))
  rw [←map_add]
  simp only [Prod.mk_add_mk,add_zero,zero_add]

/-- Exactly the recursive native stacked inverse: its last
Jacobian is at the same observed center, not an independent chart. -/
theorem inverse_append (e : S≃S) (c : S→X) (f : X→B≃B) (y : S×B)
    (he : DifferentiableAt ℝ e.symm y.1) (hc : DifferentiableAt ℝ c y.1)
    (hF : DifferentiableAt ℝ (fun z : X×B=>(f z.1).symm z.2) (c y.1,y.2)) :
    |(fderiv ℝ (extend e c f).symm y).det| =
      |(fderiv ℝ e.symm y.1).det| * |(fderiv ℝ (f (c y.1)).symm y.2).det| := by
  change |(fderiv ℝ (fun z : S×B=>(e.symm z.1,(f (c z.1)).symm z.2)) y).det|=_
  rw [pair_deriv _ _ _ _ he hc hF,triangular_det,abs_mul]
end
end ColdStartV13.VisitStackTriangularDet
#print axioms ColdStartV13.VisitStackTriangularDet.triangular_det
#print axioms ColdStartV13.VisitStackTriangularDet.inverse_append
