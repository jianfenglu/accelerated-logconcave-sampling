import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import ColdStartV13.VisitGramGeometry

/-! The inverse-transpose at a frozen full-array output of a chart replacing
one isometrically embedded row.  Complement directions are fixed exactly,
so their number is absent from the squared derivative price. -/

namespace ColdStartV13.V0806PaddedTranspose
open ContinuousLinearMap
open VisitGramGeometry

noncomputable section
variable {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A]

/-- Vertical pullback for an arbitrary tested covector, not just an embedded root. -/
theorem pullback (R : X →L[ℝ] A) (f : X → X) (y u : A)
    (hf : DifferentiableAt ℝ f (R.adjoint y)) :
    (fderiv ℝ (fun b : A => b + R (f (R.adjoint b) - R.adjoint b)) y).adjoint u =
      u + R ((fderiv ℝ f (R.adjoint y)).adjoint (R.adjoint u) - R.adjoint u) := by
  let D := fderiv ℝ f (R.adjoint y)
  have hD : HasFDerivAt (fun b : A => b + R (f (R.adjoint b) - R.adjoint b))
      (ContinuousLinearMap.id ℝ A + R.comp ((D.comp R.adjoint) - R.adjoint)) y :=
    (hasFDerivAt_id y).add (R.hasFDerivAt.comp y
      ((hf.hasFDerivAt.comp y R.adjoint.hasFDerivAt).sub R.adjoint.hasFDerivAt))
  rw [hD.fderiv, map_add, adjoint_comp, map_sub, adjoint_comp, adjoint_adjoint,
    add_apply, adjoint_id, id_apply, comp_apply, sub_apply, comp_apply, map_sub]

/-- The frozen-position derivative of the *whole* inverse-transposed
covector has exactly the small-row Hilbert--Schmidt norm, not merely a
bound by the HS norm of the whole ambient derivative matrix. -/
theorem frozen (R : X →L[ℝ] A) (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X)
    (f : X → X → X) (y u : A) (x : X)
    (hf : ∀ a, DifferentiableAt ℝ (f a) (R.adjoint y))
    (hG : DifferentiableAt ℝ (fun a => (fderiv ℝ (f a) (R.adjoint y)).adjoint (R.adjoint u)) x)
    {J : Type*} [Fintype J] (e : OrthonormalBasis J ℝ X) :
    let G := fun a => (fderiv ℝ (f a) (R.adjoint y)).adjoint (R.adjoint u)
    let K := fun a => (fderiv ℝ (fun b : A => b + R (f a (R.adjoint b) - R.adjoint b)) y).adjoint u
    ‖K x - u‖ = ‖G x - R.adjoint u‖ ∧
      hsSq e (fderiv ℝ K x) = hsSq e (fderiv ℝ G x) := by
  intro G K
  have hRw := (R.norm_map_iff_adjoint_comp_self).2 hR
  have hK : K = fun a => u + R (G a - R.adjoint u) :=
    funext fun a => pullback R (f a) y u (hf a)
  constructor
  · rw [hK]
    simp only [add_sub_cancel_left, hRw]
  · have hd : fderiv ℝ K x = R.comp (fderiv ℝ G x) := by
      rw [hK]
      exact ((R.hasFDerivAt.comp x (hG.hasFDerivAt.sub_const (R.adjoint u))).const_add u).fderiv
    simp only [hd, hsSq, comp_apply, hRw]

/-- The tested derivative exists on the fixed-observation slice of any C³ chart. -/
theorem diff_fixed_transpose (f : X → X → X)
    (hf : ContDiff ℝ 3 (fun y : X × X => f y.1 y.2)) (w v : X) :
    Differentiable ℝ (fun x => (fderiv ℝ (f x) w).adjoint v) := by
  let F : X × X → X := fun y => f y.1 y.2
  let B : ((X × X) →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    (compL ℝ X (X × X) X).flip (inr ℝ X X)
  have hB : ∀ x, fderiv ℝ (f x) w = B (fderiv ℝ F (x,w)) := fun x =>
    (((hf.differentiable (by norm_num) (x,w)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) x w))).fderiv
  let J := (adjoint.toContinuousLinearEquiv : (X →L[ℝ] X) ≃L[ℝ] (X →L[ℝ] X)).toContinuousLinearMap
  let V := ContinuousLinearMap.apply ℝ X v
  have h : Differentiable ℝ (fun x : X => V (J (B (fderiv ℝ F (x,w))))) :=
    (V.differentiable.comp (J.differentiable.comp (B.differentiable.comp
      ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const w))))))
  simp only [hB]
  exact h

#print axioms diff_fixed_transpose
#print axioms pullback
#print axioms frozen
end
end ColdStartV13.V0806PaddedTranspose
