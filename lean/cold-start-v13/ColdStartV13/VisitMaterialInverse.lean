import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Inverse pullback derivative in the spatial noise coordinate. For a
local chart, apply to `B = D_W A`, `C = D_x A`, `J = B⁻¹`, so the
conclusion is the literal formula for `D_W M`, with `M=-J C`. -/
namespace ColdStartV13.VisitMaterialInverse

variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable section
open ContinuousLinearMap

theorem inverse_pullback_derivative
    (B : W → E →L[ℝ] E) (C : W → X →L[ℝ] E)
    (DB : W →L[ℝ] (E →L[ℝ] E)) (DC : W →L[ℝ] (X →L[ℝ] E))
    (w k : W) (u : (E →L[ℝ] E)ˣ) (hu : (↑u : E →L[ℝ] E) = B w)
    (hB : HasFDerivAt B DB w) (hC : HasFDerivAt C DC w) :
    let J : E →L[ℝ] E := ↑u⁻¹
    let M : W → X →L[ℝ] E := fun z => -((Ring.inverse (B z)).comp (C z))
    fderiv ℝ M w k = - (J.comp ((DB k).comp (M w))) - J.comp (DC k) := by
  intro J M
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hJ := hi.comp w hB
  have hh := ((hJ.clm_comp hC).neg).fderiv
  have hPoint : Ring.inverse (B w) = J := by
    rw [← hu]
    exact Ring.inverse_unit u
  change fderiv ℝ M w k = _
  rw [show fderiv ℝ M w = _ from hh]
  have hM : M w = -(J.comp (C w)) := by simp [M, hPoint]
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, mulLeftRight_apply, hPoint, hM]
  ext y
  change -(J (DC k y) + -(J (DB k (J (C w y))))) =
    -(J (DB k (-(J (C w y))))) - J (DC k y)
  simp only [map_neg, neg_neg]
  abel

/-- A tested-column bound that uses the mixed Hessian only where the
manuscript needs it, namely on `(k,M e)` and on `(k,e)`. -/
theorem inverse_pullback_tested_bound
    (B : W → E →L[ℝ] E) (C : W → X →L[ℝ] E)
    (DB : W →L[ℝ] (E →L[ℝ] E)) (DC : W →L[ℝ] (X →L[ℝ] E))
    (w k : W) (e : X) (u : (E →L[ℝ] E)ˣ) (hu : (↑u : E →L[ℝ] E) = B w)
    (hB : HasFDerivAt B DB w) (hC : HasFDerivAt C DC w) :
    let J : E →L[ℝ] E := ↑u⁻¹
    let M : W → X →L[ℝ] E := fun z => -((Ring.inverse (B z)).comp (C z))
    ‖fderiv ℝ M w k e‖ ≤ ‖J‖ * (‖DB k (M w e)‖ + ‖DC k e‖) := by
  intro J M
  have hh := inverse_pullback_derivative B C DB DC w k u hu hB hC
  change fderiv ℝ M w k = _ at hh
  rw [hh]
  change ‖-(J (DB k (M w e))) - J (DC k e)‖ ≤ _
  rw [mul_add]
  have h₁ : ‖-(J (DB k (M w e)))‖ ≤ ‖J‖ * ‖DB k (M w e)‖ := by
    rw [norm_neg]
    exact J.le_opNorm (DB k (M w e))
  exact (norm_sub_le (-(J (DB k (M w e)))) (J (DC k e))).trans
    (add_le_add h₁ (J.le_opNorm (DC k e)))

/-- Actual chart specialization: both mixed Hessian blocks are
derivatives of the same C² map, not independently supplied tensors. -/
theorem chart_inverse_pullback_derivative
    (A : X × E → E) (hA : ContDiff ℝ 2 A) (x : X) (w k : E)
    (u : (E →L[ℝ] E)ˣ)
    (hu : (↑u : E →L[ℝ] E) =
      (fderiv ℝ A (x,w)).comp (ContinuousLinearMap.inr ℝ X E)) :
    let B := fun z : E => (fderiv ℝ A (x,z)).comp (ContinuousLinearMap.inr ℝ X E)
    let C := fun z : E => (fderiv ℝ A (x,z)).comp (ContinuousLinearMap.inl ℝ X E)
    let J : E →L[ℝ] E := ↑u⁻¹
    let M := fun z => -((Ring.inverse (B z)).comp (C z))
    fderiv ℝ M w k =
      - (J.comp ((fderiv ℝ B w k).comp (M w))) - J.comp (fderiv ℝ C w k) := by
  intro B C J M
  have hD : ContDiff ℝ 1 (fun z : E => fderiv ℝ A (x,z)) :=
    (hA.fderiv_right (m:=1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hB : DifferentiableAt ℝ B w := (hD.clm_comp contDiff_const).differentiable_one w
  have hC : DifferentiableAt ℝ C w := (hD.clm_comp contDiff_const).differentiable_one w
  exact inverse_pullback_derivative B C _ _ w k u hu hB.hasFDerivAt hC.hasFDerivAt

end
end ColdStartV13.VisitMaterialInverse
