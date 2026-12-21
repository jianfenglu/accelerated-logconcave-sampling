import ColdStartV13.GainSkewRegularity

/-!
# Joint differentiability of the source inverse-times-center coefficient

Fiberwise inversion is promoted to inversion of the actual triangular
map on (external center, datum). This avoids choosing unrelated
per-center inverses when constructing the adaptive Gaussian clock.
-/
namespace ColdStartV13.GainTriangularC1

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def triangular (φ : E → E ≃ E) : (E×E) ≃ (E×E) where
  toFun z := (z.1,φ z.1 z.2)
  invFun z := (z.1,(φ z.1).symm z.2)
  left_inv z := Prod.ext rfl ((φ z.1).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((φ z.1).apply_symm_apply z.2)

omit [FiniteDimensional ℝ E] in
theorem triangular_contDiff (φ : E → E ≃ E)
    (hA : ContDiff ℝ 2 (fun z : E×E => φ z.1 z.2)) :
    ContDiff ℝ 2 (triangular φ) := contDiff_fst.prodMk hA

private theorem triangular_inverse_contDiff (φ : E → E ≃ E)
    (hA : ContDiff ℝ 2 (fun z : E×E => φ z.1 z.2))
    (hInv : ∀ x, Differentiable ℝ (φ x).symm) : ContDiff ℝ 2 (triangular φ).symm := by
  apply contDiff_iff_contDiffAt.mpr
  let T := triangular φ
  intro y
  let z := T.symm y
  let A := fun z : E×E => φ z.1 z.2
  let D := (ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ A z)
  have hA' : ContDiff ℝ 2 A := hA
  have hD : HasFDerivAt T D z :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk
      ((hA'.differentiable (by norm_num) z).hasFDerivAt)
  have hV : HasFDerivAt (φ z.1) ((fderiv ℝ A z).comp (ContinuousLinearMap.inr ℝ E E)) z.2 :=
    ((hA'.differentiable (by norm_num) z).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2))
  let B := fderiv ℝ (φ z.1).symm (φ z.1 z.2)
  have hBV : B.comp ((fderiv ℝ A z).comp (ContinuousLinearMap.inr ℝ E E)) =
      ContinuousLinearMap.id ℝ E := by
    have hc := (((hInv z.1) (φ z.1 z.2)).hasFDerivAt.comp z.2 hV).fderiv
    rw [show ((φ z.1).symm ∘ φ z.1 : E→E) = id from funext (φ z.1).symm_apply_apply,
      fderiv_id] at hc
    exact hc.symm
  have hi : Function.Injective D := by
    intro v w hvw
    have hfst := congrArg Prod.fst hvw
    change v.1=w.1 at hfst
    have hsnd := congrArg Prod.snd hvw
    change fderiv ℝ A z v=fderiv ℝ A z w at hsnd
    have hsub : v-w = (ContinuousLinearMap.inr ℝ E E) (v.2-w.2) := by
      apply Prod.ext
      · change v.1-w.1=0
        rw [hfst,sub_self]
      · rfl
    have hz : fderiv ℝ A z ((ContinuousLinearMap.inr ℝ E E) (v.2-w.2)) = 0 := by
      rw [← hsub,map_sub,hsnd,sub_self]
    apply Prod.ext hfst
    apply sub_eq_zero.mp
    have h := congrArg (fun (L : E→L[ℝ]E) => L (v.2-w.2)) hBV
    change B (fderiv ℝ A z ((ContinuousLinearMap.inr ℝ E E) (v.2-w.2))) = v.2-w.2 at h
    rw [hz,map_zero] at h
    exact h.symm
  have hs := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp hi
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hL : HasFDerivAt T (L : (E×E) →L[ℝ] (E×E)) z := hD
  have hTc := (triangular_contDiff φ hA).contDiffAt (x:=z)
  have hstrict := hTc.hasStrictFDerivAt' hL (by norm_num)
  let R := hTc.localInverse hL (by norm_num)
  have hR : ContDiffAt ℝ 2 R (T z) := hTc.to_localInverse hL (by norm_num)
  have hRight : ∀ᶠ q in nhds (T z), T (R q) = q := hstrict.eventually_right_inverse
  have hEq : (⇑T.symm) =ᶠ[nhds (T z)] R := by
    filter_upwards [hRight] with q hq
    apply T.injective
    rw [T.apply_symm_apply,hq]
  have he : T z=y := T.apply_symm_apply y
  rw [← he]
  exact hR.congr_of_eventuallyEq hEq

def jointM (φ : E → E ≃ E) (z : E×E) : E →L[ℝ] E :=
  let Ti := fderiv ℝ (triangular φ).symm (triangular φ z)
  let A := fun z : E×E => φ z.1 z.2
  show E →L[ℝ] E from -(((ContinuousLinearMap.snd ℝ E E).comp (Ti.comp (ContinuousLinearMap.inr ℝ E E))).comp
    ((fderiv ℝ A z).comp (ContinuousLinearMap.inl ℝ E E)))

theorem jointM_contDiff (φ : E → E ≃ E)
    (hA : ContDiff ℝ 2 (fun z : E×E => φ z.1 z.2))
    (hInv : ∀ x, Differentiable ℝ (φ x).symm) :
    ContDiff ℝ 1 (jointM φ) := by
  have dA := hA.fderiv_right (m:=1) (by norm_num)
  have dInv := ((triangular_inverse_contDiff φ hA hInv).fderiv_right (m:=1) (by norm_num)).comp
    ((triangular_contDiff φ hA).of_le (by norm_num))
  exact ((contDiff_const (c:=ContinuousLinearMap.snd ℝ E E) |>.clm_comp
    (dInv.clm_comp (contDiff_const (c:=ContinuousLinearMap.inr ℝ E E)))).clm_comp
    (dA.clm_comp (contDiff_const (c:=ContinuousLinearMap.inl ℝ E E)))).neg

/-- The joint C¹ expression is exactly the manuscript's local fiber
inverse derivative composed with the external-center derivative. -/
theorem jointM_eq_scalar (φ : E → E ≃ E)
    (hA : ContDiff ℝ 2 (fun z : E×E => φ z.1 z.2))
    (hInv : ∀ x, Differentiable ℝ (φ x).symm) (x w : E) :
    jointM φ (x,w) =
      -((fderiv ℝ (φ x).symm (φ x w)).comp (fderiv ℝ (fun b => φ b w) x)) := by
  let A := fun z : E×E => φ z.1 z.2
  let T := triangular φ
  have hTI := triangular_inverse_contDiff φ hA hInv
  have hX :
      fderiv ℝ (fun b => φ b w) x =
        (fderiv ℝ A (x,w)).comp (ContinuousLinearMap.inl ℝ E E) := by
    exact (((hA.differentiable (by norm_num) (x,w)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)).fderiv
  have hI :
      fderiv ℝ (φ x).symm (φ x w) =
        (ContinuousLinearMap.snd ℝ E E).comp
          ((fderiv ℝ T.symm (T (x,w))).comp (ContinuousLinearMap.inr ℝ E E)) := by
    exact ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp (φ x w)
      (((hTI.differentiable (by norm_num) (T (x,w))).hasFDerivAt).comp (φ x w)
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) x (φ x w)))).fderiv
  rw [hI,hX]
  rfl

end
end ColdStartV13.GainTriangularC1
