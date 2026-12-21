import ColdStartV13.GaussianSobolev
import ColdStartV13.CurvatureBridge
import ColdStartV13.ImplicitRowStarCML

open Set Filter MeasureTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.CurvatureBridge
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML

namespace ColdStartV13.GainHeatReactionEnergy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem symmetric_positive_bilinear_square_le
    (B : V ι →L[ℝ] V ι →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (hsym : ∀ u v, B u v = B v u) (u v : V ι) :
    (B u v)^2 ≤ B u u * B v v := by
  have hExp (s t : ℝ) : B (s • u + t • v) (s • u + t • v) =
      s^2*B u u + 2*s*t*B u v + t^2*B v v := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hsym v u]
    ring
  have hu := hB u
  have hv := hB v
  rcases hu.eq_or_lt with hu | hu
  · rcases hv.eq_or_lt with hv | hv
    · have h₁ := hB ((1:ℝ) • u + (1:ℝ) • v)
      have h₂ := hB ((1:ℝ) • u + (-1:ℝ) • v)
      rw [hExp,← hu,← hv] at h₁ h₂
      have hz : B u v = 0 := by linarith
      rw [hz,← hu,← hv]
      norm_num
    · have h₁ := hB (B v v • u + (-B u v) • v)
      rw [hExp,← hu] at h₁
      have h₂ : 0 ≤ B v v * (-(B u v)^2) := by nlinarith only [h₁]
      have h₃ := nonneg_of_mul_nonneg_right h₂ hv
      nlinarith
  · have h₁ := hB (B u v • u + (-B u u) • v)
    rw [hExp] at h₁
    have h₂ : 0 ≤ B u u * (B u u * B v v - (B u v)^2) := by nlinarith only [h₁]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₂ hu)

set_option maxHeartbeats 1000000 in
private theorem tested_row_square_le (B : V ι→L[ℝ]V ι→L[ℝ]ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hB : ∀ v, 0 ≤ B v v) (hUpper : ∀ v, B v v ≤ a*‖v‖^2)
    (hsym : ∀ u v, B u v = B v u) (w : V ι) :
    (∑ i, (B w (basisDir i))^2) ≤ a * B w w := by
  let v : V ι := WithLp.toLp 2 (fun i => B w (basisDir i))
  have hv : (∑ i, (B w (basisDir i)) • basisDir i) = v := basisDir_sum v
  have hS : ‖v‖^2 = ∑ i, (B w (basisDir i))^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl (fun i _ => by simp [v,Real.norm_eq_abs,sq_abs])
  have hE : B w v = ‖v‖^2 := by
    rw [hS,← hv,map_sum]
    simp only [map_smul,smul_eq_mul,pow_two]
  have hC := symmetric_positive_bilinear_square_le B hB hsym w v
  rw [hE] at hC
  have hD := hC.trans (mul_le_mul_of_nonneg_left (hUpper v) (hB w))
  rw [← hS]
  by_cases h : v=0
  · simp only [h,norm_zero,zero_pow (by norm_num : 2≠0)]
    exact mul_nonneg ha (hB w)
  · have hP := sq_pos_of_pos (norm_pos_iff.mpr h)
    have hNZ : (0:ℝ) ≤ ‖v‖^2*(a*B w w - ‖v‖^2) := by nlinarith only [hD]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hNZ hP)

set_option maxHeartbeats 1000000 in
/-- Squared tested row of the Hessian-square reaction. The dimension-free
price is a³ times the input test's true Hessian quadratic form. -/
theorem tested_hessian_square_reaction_le {P : V ι→ℝ} (hP : ContDiff ℝ 2 P)
    {α a : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hB : HessianBounds P α a)
    (y w : V ι) :
    let B := fderiv ℝ (fderiv ℝ P) y
    (∑ i : ι, (∑ j : ι, B w (basisDir j)*B (basisDir i) (basisDir j))^2) ≤
      a^3*B w w := by
  intro B
  have hn (v : V ι) : 0 ≤ B v v := (mul_nonneg hα (sq_nonneg _)).trans (hB y v).1
  have hp (v : V ι) : B v v ≤ a*‖v‖^2 := (hB y v).2
  have hs (u v : V ι) : B u v = B v u :=
    (hP.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq u v
  let v : V ι := WithLp.toLp 2 (fun i => B w (basisDir i))
  have hv : (∑ i, (B w (basisDir i)) • basisDir i) = v := basisDir_sum v
  have hS : ‖v‖^2 = ∑ i, (B w (basisDir i))^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl (fun i _ => by simp [v,Real.norm_eq_abs,sq_abs])
  have he (i : ι) : (∑ j : ι, B w (basisDir j)*B (basisDir i) (basisDir j)) = B v (basisDir i) := by
    rw [hs v (basisDir i),← hv,map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [he]
  calc
    _ ≤ a*B v v := tested_row_square_le B ha hn hp hs v
    _ ≤ a*(a*‖v‖^2) := mul_le_mul_of_nonneg_left (hp v) ha
    _ = a^2 * ∑ i, (B w (basisDir i))^2 := by rw [hS]; ring
    _ ≤ a^2 * (a*B w w) :=
      mul_le_mul_of_nonneg_left (tested_row_square_le B ha hn hp hs w) (sq_nonneg _)
    _ = _ := by ring

end
end ColdStartV13.GainHeatReactionEnergy
