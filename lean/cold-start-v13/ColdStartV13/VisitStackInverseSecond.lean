import ColdStartV13.VisitFreshThirdCalculus
import ColdStartV13.VisitStackJacobianEnvelope

namespace ColdStartV13.VisitStackInverseSecond
open ColdStartV13.VisitFreshThirdCalculus
open scoped NNReal

noncomputable section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Transfer a global second-order bound from the actual forward chart
to its inverse. No smallness or pointwise regularity of the density is used. -/
theorem inverse_second_norm (e : S ≃ S) (he : ContDiff ℝ 2 e) (hi : ContDiff ℝ 2 e.symm)
    {Ki : NNReal} (hI : LipschitzWith Ki e.symm) (x : S) :
    ‖fderiv ℝ (fderiv ℝ e.symm) x‖ ≤
      (Ki:ℝ)^3*‖fderiv ℝ (fderiv ℝ e) (e.symm x)‖ := by
  let A := fderiv ℝ e (e.symm x)
  let B := fderiv ℝ e.symm x
  let P := fderiv ℝ (fderiv ℝ e) (e.symm x)
  let Q := fderiv ℝ (fderiv ℝ e.symm) x
  have hB : ‖B‖ ≤ (Ki:ℝ) := (hi.differentiable (by norm_num) x).hasFDerivAt.le_of_lipschitz hI
  have hId : (e.symm : S → S) ∘ (e : S → S) = id := funext e.symm_apply_apply
  have hId' : (e : S → S) ∘ (e.symm : S → S) = id := funext e.apply_symm_apply
  have hInv : B.comp A = ContinuousLinearMap.id ℝ S := by
    have h := fderiv_comp (e.symm x) (hi.differentiable (by norm_num) _) (he.differentiable (by norm_num) _)
    rw [hId, e.apply_symm_apply, fderiv_id] at h
    exact h.symm
  have hQuad (u v : S) : Q u v = -(B (P (B u) (B v))) := by
    have h := second_chain he hi x u v
    rw [hId'] at h
    have h0 : fderiv ℝ (fderiv ℝ (_root_.id : S → S)) x = 0 := by
      have hh : fderiv ℝ (_root_.id : S → S) = fun _ => ContinuousLinearMap.id ℝ S :=
        funext (fun _ => fderiv_id)
      rw [hh]
      simp
    rw [h0,zero_apply,zero_apply] at h
    have h₁ : A (Q u v) = -P (B u) (B v) := by
      change 0 = P (B u) (B v) + A (Q u v) at h
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)
    have h₂ := congrArg B h₁
    rw [map_neg] at h₂
    change (B.comp A) (Q u v) = _ at h₂
    rwa [hInv,ContinuousLinearMap.id_apply] at h₂
  change ‖Q‖ ≤ _
  apply Q.opNorm_le_bound (by positivity)
  intro u
  apply (Q u).opNorm_le_bound (by positivity)
  intro v
  have hBu := (B.le_opNorm u).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg u))
  have hBv := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  have hP : ‖P (B u) (B v)‖ ≤ (‖P‖*((Ki:ℝ)*‖u‖))*((Ki:ℝ)*‖v‖) := by
    refine ((P (B u)).le_opNorm (B v)).trans ?_
    exact mul_le_mul ((P.le_opNorm (B u)).trans
      (mul_le_mul_of_nonneg_left hBu (norm_nonneg _))) hBv (norm_nonneg _) (by positivity)
  calc
    ‖Q u v‖ = ‖B (P (B u) (B v))‖ := by rw [hQuad,norm_neg]
    _ ≤ ‖B‖*‖P (B u) (B v)‖ := B.le_opNorm _
    _ ≤ (Ki:ℝ)*((‖P‖*((Ki:ℝ)*‖u‖))*((Ki:ℝ)*‖v‖)) :=
      mul_le_mul hB hP (norm_nonneg _) Ki.coe_nonneg
    _ = _ := by dsimp [P]; ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem bilinear_value_bound (M : E →L[ℝ] E →L[ℝ] F) (u v : E) :
    ‖M u v‖ ≤ ‖M‖*‖u‖*‖v‖ :=
  ((M u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (M.le_opNorm u) (norm_nonneg _))

/-- Pointwise second-order norm version of the genuine composed chart
identity. It applies to the local finite row charts and the triangular
ancestral composition without strengthening their differentiability. -/
theorem composition_second_norm {f : E → F} {g : S → E}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : S) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ g)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (g x)‖*‖fderiv ℝ g x‖^2 +
      ‖fderiv ℝ f (g x)‖*‖fderiv ℝ (fderiv ℝ g) x‖ := by
  let G := fderiv ℝ g x
  let P := fderiv ℝ (fderiv ℝ f) (g x)
  let Q := fderiv ℝ (fderiv ℝ g) x
  let A := fderiv ℝ f (g x)
  let B := ‖P‖*‖G‖^2+‖A‖*‖Q‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg _))
  intro v
  rw [second_chain hf hg]
  change ‖P (G u) (G v)+A (Q u v)‖ ≤ B*‖u‖*‖v‖
  have h1 : ‖P (G u) (G v)‖ ≤ ‖P‖*(‖G‖*‖u‖)*(‖G‖*‖v‖) :=
    (bilinear_value_bound P (G u) (G v)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (G.le_opNorm u) (norm_nonneg P))
        (G.le_opNorm v) (norm_nonneg _) (by positivity))
  have h2 : ‖A (Q u v)‖ ≤ ‖A‖*(‖Q‖*‖u‖*‖v‖) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bilinear_value_bound Q u v) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [B]; ring))

#print axioms inverse_second_norm
#print axioms composition_second_norm
end
end ColdStartV13.VisitStackInverseSecond
