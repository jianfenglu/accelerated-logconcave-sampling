import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace ColdStartV13.VisitStackInverseDefect

open ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An inverse defect is the negative forward defect tested at the inverse point. -/
private theorem inverseDefect (G : X ≃ X) (A : X → Y)
    (hG : LipschitzWith 2 G.symm) (hdG : Differentiable ℝ G.symm)
    (hdA : Differentiable ℝ (fun w => A (G w) - A w))
    {B : ℝ} (hA : ∀ y, ‖fderiv ℝ (fun w => A (G w) - A w) y‖ ≤ B)
    (y : X) : ‖fderiv ℝ (fun w => A (G.symm w) - A w) y‖ ≤ 2 * B := by
  let F : X → Y := fun w => A (G w) - A w
  have hEq : (fun w => A (G.symm w) - A w) = -(F ∘ (G.symm : X → X)) := by
    funext w
    simp [F, Function.comp_def, neg_sub]
  have hdF : Differentiable ℝ F := hdA
  have hd := ((hdF (G.symm y)).hasFDerivAt.comp y (hdG y).hasFDerivAt).neg
  have hD : ‖fderiv ℝ (G.symm : X → X) y‖ ≤ 2 :=
    norm_fderiv_le_of_lipschitz ℝ hG
  rw [hEq, hd.fderiv, norm_neg]
  calc
    _ ≤ ‖fderiv ℝ F (G.symm y)‖ * ‖fderiv ℝ (G.symm : X → X) y‖ := opNorm_comp_le _ _
    _ ≤ B * 2 := mul_le_mul (hA (G.symm y)) hD (norm_nonneg _) ((norm_nonneg _).trans (hA (G.symm y)))
    _ = 2 * B := mul_comm _ _

/-- Transfer a forward array-defect estimate to the inverse of the same
radius-conjugated chart, without reselecting its witness. -/
theorem conjugatedInverse (C : (X × Y) ≃ (X × Y)) (L : (X × Y) ≃L[ℝ] (X × Y))
    (hC : Differentiable ℝ C) (hI : Differentiable ℝ C.symm)
    {B : ℝ} (hA : ∀ y, ‖fderiv ℝ (fun w => (C (L.symm w)).2 - (L.symm w).2) y‖ ≤ B) :
    let G := (L.symm.toEquiv.trans C).trans L.toEquiv
    LipschitzWith 2 G.symm →
      ∀ y, ‖fderiv ℝ (fun w => (L.symm (G.symm w)).2 - (L.symm w).2) y‖ ≤ 2 * B := by
  intro G hG y
  let A : X × Y → Y := fun w => (L.symm w).2
  have hEq : (fun w => A (G w) - A w) = fun w => (C (L.symm w)).2 - (L.symm w).2 := by
    funext w
    change (L.symm (L (C (L.symm w)))).2 - (L.symm w).2 = _
    rw [L.symm_apply_apply]
  have hdG : Differentiable ℝ (G.symm : X × Y → X × Y) :=
    L.toContinuousLinearMap.differentiable.comp (hI.comp L.symm.toContinuousLinearMap.differentiable)
  have hdA : Differentiable ℝ (fun w => A (G w) - A w) := by
    rw [hEq]
    let S := ContinuousLinearMap.snd ℝ X Y
    exact (S.differentiable.comp (hC.comp L.symm.toContinuousLinearMap.differentiable)).sub
      (S.differentiable.comp L.symm.toContinuousLinearMap.differentiable)
  have hB (w : X × Y) : ‖fderiv ℝ (fun v => A (G v) - A v) w‖ ≤ B := by
    rw [hEq]
    exact hA w
  exact inverseDefect G A hG hdG hdA hB y

end ColdStartV13.VisitStackInverseDefect
