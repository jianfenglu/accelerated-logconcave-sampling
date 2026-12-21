import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Time-local symbols of the conditioned horizontal gain

The coefficient identity and first inverse derivative do not divide
by the horizontal gain. The analytic inputs are ordinary local C²
regularity and the original scalar velocity, not an assumed mixed
derivative or a Gaussian force-jet estimate.
-/

namespace ColdStartV13.HorizontalGainSymbols
open Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => E×E

/-- Spatial derivative of the actual affine posterior center, after
inverting the extended transport's spatial derivative. -/
theorem force_center_block (Y : X→X) (f : E→E) (r b : ℝ) (x : X)
    (hY : DifferentiableAt ℝ Y x)
    (hInv : (fderiv ℝ Y x).IsInvertible)
    (hf : DifferentiableAt ℝ f ((r • (Y x).1)+(r*b) • (Y x).2)) :
    let Q := fun p => f ((r • (Y p).1)+(r*b) • (Y p).2)
    let J := (fderiv ℝ Y x).inverse
    ((fderiv ℝ Q x).comp (J.comp (inl ℝ E E))) =
      r • fderiv ℝ f ((r • (Y x).1)+(r*b) • (Y x).2) := by
  intro Q J
  let C : X→L[ℝ]E := r • fst ℝ E E + (r*b) • snd ℝ E E
  have hCY (p : X) : C (Y p) = r • (Y p).1+(r*b) • (Y p).2 := by
    simp [C]
  have hQ : HasFDerivAt Q ((fderiv ℝ f (C (Y x))).comp (C.comp (fderiv ℝ Y x))) x := by
    rw [← hCY x] at hf
    exact hf.hasFDerivAt.comp x (C.hasFDerivAt.comp x hY.hasFDerivAt)
  rw [hQ.fderiv]
  ext v
  change (fderiv ℝ f (C (Y x))) (C ((fderiv ℝ Y x) ((fderiv ℝ Y x).inverse (v,0)))) =
    r • (fderiv ℝ f (r • (Y x).1+(r*b) • (Y x).2)) v
  rw [hInv.self_apply_inverse, hCY]
  simp [C]

/-- Commute a terminal time derivative with the full spatial derivative on the
extended (scaled center, W) input, from symmetry of the genuine joint Hessian. -/
private theorem time_space_jet (Y : ℝ×X→X) (v : ℝ) (x : X)
    (hY : ContDiffAt ℝ 2 Y (v,x)) :
    HasDerivAt
      (fun t => (fderiv ℝ Y (t,x)).comp (inr ℝ ℝ X))
      (fderiv ℝ (fun p => fderiv ℝ Y (v,p) ((1:ℝ), (0:X))) x) v := by
  let F := fderiv ℝ Y
  let U := inr ℝ ℝ X
  let V := inl ℝ ℝ X
  let e : ℝ×X := (1,0)
  have hF : DifferentiableAt ℝ F (v,x) :=
    (hY.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have hL := ((hF.hasFDerivAt.comp v (hasFDerivAt_prodMk_left (𝕜:=ℝ) v x)).hasDerivAt)
  have hU := hL.clm_comp (hasDerivAt_const v U)
  have hS := (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) v x)).clm_apply
    (hasFDerivAt_const e x)
  change HasFDerivAt (fun p => F (v,p) e) _ x at hS
  rw [hS.fderiv]
  change HasDerivAt (fun t => (F (t,x)).comp U) _ v
  refine hU.congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro w
  have hs := (hY.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq e (U w)
  simpa [F,U,V,e,add_apply,comp_apply,ContinuousLinearMap.inl_apply] using hs

section Inverse
variable [CompleteSpace E]

/-- Exact local scalar-gain symbol. If Y is the smooth extended terminal flow
and its actual local velocity is `−r b' e₁ Q`, the pointwise inverse Jacobian
satisfies `J_v = r b' J e₁ (D Q) J`. No divided gain and no Volterra derivative. -/
theorem conditioned_horizontal_inverse_jet (Y : ℝ×X→X) (Q : X→E)
    (v r b' : ℝ) (x : X) (hY : ContDiffAt ℝ 2 Y (v,x))
    (hQ : DifferentiableAt ℝ Q x)
    (hVel : (fun p => fderiv ℝ Y (v,p) ((1:ℝ),(0:X))) =ᶠ[𝓝 x]
      (fun p => (-r*b') • (inr ℝ E E) (Q p)))
    (hInv : ((fderiv ℝ Y (v,x)).comp (inr ℝ ℝ X)).IsInvertible) :
    let J := fun t => ((fderiv ℝ Y (t,x)).comp (inr ℝ ℝ X)).inverse
    HasDerivAt J
      ((r*b') • ((J v).comp ((inr ℝ E E).comp ((fderiv ℝ Q x).comp (J v))))) v := by
  intro J
  let A := fun t => (fderiv ℝ Y (t,x)).comp (inr ℝ ℝ X)
  let B := fderiv ℝ Q x
  let S : E→L[ℝ]X := inr ℝ E E
  have hvQ : HasFDerivAt (fun p => (-r*b') • S (Q p)) ((-r*b') • (S.comp B)) x :=
    by
      have H := (((-r*b') • S).hasFDerivAt.comp x hQ.hasFDerivAt)
      change HasFDerivAt (fun p => ((-r*b') • S) (Q p)) (((-r*b') • S).comp B) x at H
      simpa only [smul_apply,smul_comp] using H
  have hv := hvQ.congr_of_eventuallyEq hVel
  have hA : HasDerivAt A ((-r*b') • (S.comp B)) v :=
    (time_space_jet Y v x hY).congr_deriv hv.fderiv
  obtain ⟨e,he⟩ := hInv
  let u := (ContinuousLinearEquiv.unitsEquiv ℝ X).symm e
  have hu' : (↑u : X→L[ℝ]X) = A v := he
  have hJ : J v = (↑u⁻¹ : X→L[ℝ]X) := by
    change (A v).inverse = _
    rw [← ringInverse_eq_inverse,← hu',Ring.inverse_unit]
  have h := (hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivAt_of_eq v hA hu'
  change HasDerivAt (fun t => (A t).inverse) _ v
  rw [← ringInverse_eq_inverse]
  refine h.congr_deriv ?_
  rw [hJ]
  simp only [neg_apply, mulLeftRight_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
  rw [neg_mul]
  let U₁ : X→L[ℝ]X := Units.val u⁻¹
  let L₁ : X→L[ℝ]X := U₁.comp (S.comp (B.comp U₁))
  change -((-(r*b')) • L₁) = (r*b') • L₁
  apply ContinuousLinearMap.ext
  intro z
  change -((-(r*b')) • L₁ z) = (r*b') • L₁ z
  exact (congrArg Neg.neg (_root_.neg_smul (r*b') (L₁ z))).trans (neg_neg _)

end Inverse
end
end ColdStartV13.HorizontalGainSymbols

#print axioms ColdStartV13.HorizontalGainSymbols.force_center_block
#print axioms ColdStartV13.HorizontalGainSymbols.conditioned_horizontal_inverse_jet
