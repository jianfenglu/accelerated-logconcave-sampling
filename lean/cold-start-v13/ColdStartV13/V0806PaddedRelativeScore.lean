import ColdStartV13.V0806PaddedTranspose

/-! A one-row change of variables leaves the other directions of the
*relative* score exactly unchanged (even when they are correlated with the
selected row). Consequently the small initial lag is the complete ambient
array score difference, not merely its orthogonal projection. -/
namespace ColdStartV13.V0806PaddedRelativeScore
open ContinuousLinearMap
noncomputable section
variable {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
local notation "S" => X×A

/-- Work directly with the checked relative log-ratio identity on the
raw coordinates. No marginal score or conditional independence is used. -/
theorem complement (R : X→L[ℝ]A) (C : S→S) (F : X×X→X)
    (hC : ∀ y,C y=(y.1,y.2+R (F (y.1,R.adjoint y.2)-R.adjoint y.2))) (hF : Differentiable ℝ F)
    (L L₀ : S→ℝ) (J : X×X→ℝ) (hL : Differentiable ℝ L) (h₀ : Differentiable ℝ L₀)
    (hJ : Differentiable ℝ J) (hPull : ∀ y,L (C y)=L₀ y+J (y.1,R.adjoint y.2))
    (y : S) (a : A) (ha : R.adjoint a=0) :
    fderiv ℝ L (C y) (0,a)=fderiv ℝ L₀ y (0,a) := by
  let P := fst ℝ X A
  let B := snd ℝ X A
  let Q := P.prod (R.adjoint.comp B)
  let d := (fderiv ℝ F (Q y)).comp Q
  let T := P.prod (B+R.comp (d-R.adjoint.comp B))
  have hDC : HasFDerivAt C T y := by
    rw [funext hC]
    exact P.hasFDerivAt.prodMk (B.hasFDerivAt.add (R.hasFDerivAt.comp y
      (((hF (Q y)).hasFDerivAt.comp y Q.hasFDerivAt).sub (R.adjoint.comp B).hasFDerivAt)))
  have hQ : Q (0,a)=0 := Prod.ext rfl ha
  have hT : T (0,a)=(0,a) := by
    change (0,a+R (fderiv ℝ F (Q y) (Q (0,a))-R.adjoint a))=(0,a)
    rw [hQ,ha,map_zero,sub_zero,map_zero,add_zero]
  have hEq : (L ∘ C)=(fun z=>L₀ z+J (Q z)) := funext hPull
  have h₁ := ((hL (C y)).hasFDerivAt.comp y hDC).fderiv
  have h₂ := ((h₀ y).hasFDerivAt.add ((hJ (Q y)).hasFDerivAt.comp y Q.hasFDerivAt)).fderiv
  rw [hEq] at h₁
  have hv := DFunLike.congr_fun (h₁.symm.trans h₂) (0,a)
  change fderiv ℝ L (C y) (T (0,a))=fderiv ℝ L₀ y (0,a)+fderiv ℝ J (Q y) (Q (0,a)) at hv
  simpa only [hT,hQ,map_zero,add_zero] using hv

/-- Extend a physical position test and a physical selected-row test to
*every* joint test. The complement is subtracted before applying either
test, so the cross-covariances of the old momentum never enter. -/
theorem assemble (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (K : S→L[ℝ]ℝ) (u v : X) (hx : ∀x,K (x,0)=inner ℝ u x)
    (hr : ∀x,K (0,R x)=inner ℝ v x)
    (hoff : ∀ a,R.adjoint a=0→K (0,a)=0) (y : S) :
    K y=inner ℝ u y.1+inner ℝ (R v) y.2 := by
  let a := y.2-R (R.adjoint y.2)
  have ha : R.adjoint a=0 := by
    change R.adjoint (y.2-R (R.adjoint y.2))=0
    rw [map_sub,show R.adjoint (R (R.adjoint y.2))=R.adjoint y.2 from
      DFunLike.congr_fun hR (R.adjoint y.2),sub_self]
  have he : y=(y.1,0)+(0,R (R.adjoint y.2))+(0,a) := by
    apply Prod.ext
    · change y.1=(y.1+0)+0
      simp
    · change y.2=0+R (R.adjoint y.2)+a
      dsimp only [a]
      abel
  calc
    K y=K (y.1,0)+K (0,R (R.adjoint y.2))+K (0,a) := by
      conv_lhs => rw [he]
      rw [map_add,map_add]
    _=_ := by rw [hx,hr,hoff a ha,add_zero,R.adjoint_inner_right]

#print axioms complement
#print axioms assemble
end
end ColdStartV13.V0806PaddedRelativeScore
