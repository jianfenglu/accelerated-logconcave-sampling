import ColdStartV13.PosteriorMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sharp first-order Taylor remainder for the C¹,¹ decoder potential
-/

namespace ColdStartV13.ModerateDecoderTaylor

open Set Real InnerProductSpace
open scoped RealInnerProductSpace NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem smooth_taylor_abs {V : E → ℝ} (hV : Differentiable ℝ V)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient V)) (x z : E) :
    |V (x+z)-V x-inner ℝ (gradient V x) z| ≤ (L:ℝ)/2*‖z‖^2 := by
  let c := (L:ℝ)*‖z‖^2
  let g := inner ℝ (gradient V x) z
  let f := fun t : ℝ => V (x+t • z)-t*g
  let fPlus := fun t : ℝ => f t+c/2*t^2
  let fMinus := fun t : ℝ => f t-c/2*t^2
  let D := fun t : ℝ => inner ℝ (gradient V (x+t • z)-gradient V x) z
  have hf (t : ℝ) : HasDerivAt f (D t) t := by
    have hline : HasDerivAt (fun s : ℝ => x+s • z) z t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const z).const_add x
    have hv : HasDerivAt (fun s : ℝ => V (x+s • z)) (fderiv ℝ V (x+t • z) z) t :=
      (hV (x+t • z)).hasFDerivAt.comp_hasDerivAt t hline
    have hg : HasDerivAt (fun s : ℝ => s*g) g t := by simpa using (hasDerivAt_id t).mul_const g
    have hd : D t = fderiv ℝ V (x+t • z) z-g := by
      simp only [D,g,inner_sub_left,inner_gradient_left]
    rw [hd]
    exact hv.sub hg
  have hq (t : ℝ) : HasDerivAt (fun s => c/2*s^2) (c*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul (c/2) using 1
    · rfl
    · simp only [id_eq]; ring
  have hplus (t : ℝ) : HasDerivAt fPlus (D t+c*t) t := (hf t).add (hq t)
  have hminus (t : ℝ) : HasDerivAt fMinus (D t-c*t) t := (hf t).sub (hq t)
  have hbound (t : ℝ) (ht : 0 ≤ t) : |D t| ≤ c*t := by
    have hl := hL.dist_le_mul (x+t • z) x
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht] at hl
    calc
      _ ≤ ‖gradient V (x+t • z)-gradient V x‖*‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L:ℝ)*(t*‖z‖))*‖z‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ = _ := by unfold c; ring
  have hmon : MonotoneOn fPlus (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t _ => (hplus t).continuousAt.continuousWithinAt)
    (fun t _ => (hplus t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hplus t).deriv]
      have ht' := (mem_Icc.mp (interior_subset ht)).1
      linarith only [(abs_le.mp (hbound t ht')).1])
  have hanti : AntitoneOn fMinus (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t _ => (hminus t).continuousAt.continuousWithinAt)
    (fun t _ => (hminus t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hminus t).deriv]
      have ht' := (mem_Icc.mp (interior_subset ht)).1
      linarith only [(abs_le.mp (hbound t ht')).2])
  have h₁ := hmon (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num)
  have h₂ := hanti (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num)
  simp only [fPlus,fMinus,f,zero_smul,one_smul,add_zero,zero_mul,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow,mul_zero,sub_zero,g] at h₁ h₂
  apply abs_le.mpr
  unfold c at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

end
end ColdStartV13.ModerateDecoderTaylor
