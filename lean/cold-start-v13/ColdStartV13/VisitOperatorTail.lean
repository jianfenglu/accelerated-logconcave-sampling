import ColdStartV13.SpectralEntropy
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Fourth-moment conversion of the Appendix B spectral tail. -/

namespace ColdStartV13.VisitOperatorTail

open Real Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem gammaFourth_integrable :
    IntegrableOn (fun t : ℝ => 4*t^3*exp (-t)) (Ioi 0) := by
  have h := (Real.GammaIntegral_convergent (s:=4) (by norm_num)).const_mul (4:ℝ)
  refine h.congr ?_
  apply ae_of_all
  intro t
  change 4*(exp (-t)*t^((4:ℝ)-1)) = 4*t^3*exp (-t)
  norm_num
  ring

private theorem gammaFourth_exact :
    (∫ t in Ioi (0:ℝ), 4*t^3*exp (-t)) = 24 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=1) (by norm_num) (by norm_num)
  have he : Gamma (4:ℝ) = 6 := by
    convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
  norm_num [he] at h
  have hh : (∫ t in Ioi (0:ℝ), t^3*exp (-t)) = 6 := by
    simpa [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h
  have hF : (fun t : ℝ => 4*t^3*exp (-t)) = fun t => 4*(t^3*exp (-t)) := by
    funext t
    ring
  rw [hF,integral_const_mul,hh]
  norm_num

theorem exp_tail_fourth {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Y : X → ℝ) (hy : Measurable Y) (hY : ∀ x, 0 ≤ Y x)
    {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ t, 0 ≤ t → μ {x | t < Y x} ≤ ENNReal.ofReal (B*exp (-t))) :
    (∫⁻ x, ENNReal.ofReal ((Y x)^4) ∂μ) ≤ ENNReal.ofReal (24*B) := by
  have hPow (y : ℝ) : (∫ t in (0:ℝ)..y, 4*t^3) = y^4 := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    ring
  have hL := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ hY) hy.aemeasurable
    (g:=fun t : ℝ => 4*t^3) (fun t _ => (by fun_prop : Continuous (fun t : ℝ => 4*t^3)).intervalIntegrable _ _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) (pow_nonneg (mem_Ioi.mp ht).le _))
  simp_rw [hPow] at hL
  rw [hL]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (B*exp (-t))*ENNReal.ofReal (4*t^3) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      gcongr
      exact hT t (mem_Ioi.mp ht).le
    _ = ENNReal.ofReal (24*B) := by
      have hC : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
          ENNReal.ofReal (B*exp (-t))*ENNReal.ofReal (4*t^3) =
          ENNReal.ofReal (B*(4*t^3*exp (-t))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [← ENNReal.ofReal_mul (mul_nonneg hB (exp_pos _).le)]
        congr 1
        ring
      rw [lintegral_congr_ae hC]
      rw [← ofReal_integral_eq_lintegral_ofReal (gammaFourth_integrable.const_mul B) ?_,
        integral_const_mul,gammaFourth_exact,mul_comm]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hB (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (mem_Ioi.mp ht).le _))
        (exp_pos _).le)

theorem spectral_excess_fourth {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → ℝ) (hm : Measurable T) {d k b : ℝ} (hd : 0 < d) (hk : 0 < k)
    (price : ∀ s, b ≤ s → ∃ m : ℝ, 0 ≤ m ∧
      μ {x | s < T x} ≤ ENNReal.ofReal m ∧
      (0 < m → s*m ≤ m+k*m*log (d/m))) :
    (∫⁻ x, ENNReal.ofReal ((max 0 ((T x-b)/k))^4) ∂μ) ≤
      ENNReal.ofReal (24*d*exp (-(b-1)/k)) := by
  let Y := fun x => max 0 ((T x-b)/k)
  have hY : Measurable Y := measurable_const.max ((hm.sub_const _).div_const _)
  have hB : 0 ≤ d*exp (-(b-1)/k) := by positivity
  have hT (t : ℝ) (ht : 0 ≤ t) :
      μ {x | t < Y x} ≤ ENNReal.ofReal (d*exp (-(b-1)/k)*exp (-t)) := by
    let s := b+k*t
    have hs : b ≤ s := by dsimp [s]; nlinarith [mul_nonneg hk.le ht]
    obtain ⟨m,hm₀,hmM,hmP⟩ := price s hs
    have he : {x | t < Y x} = {x | s < T x} := by
      ext x
      change t < max 0 ((T x-b)/k) ↔ s < T x
      rw [lt_max_iff,or_iff_right (not_lt_of_ge ht),lt_div_iff₀ hk]
      dsimp [s]
      constructor <;> intro hh <;> linarith
    rw [he]
    refine hmM.trans (ENNReal.ofReal_le_ofReal ?_)
    have hS := SpectralEntropy.spectral_tail hd hm₀ hk hmP
    refine hS.trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    dsimp [s]
    field_simp
    ring
  refine (exp_tail_fourth μ Y hY (fun _ => le_max_left _ _) hB hT).trans_eq ?_
  congr 1
  ring

private theorem fourth_add (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h1 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h2 : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith [sq_nonneg (a^2-b^2)]
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc
    _ = ((a+b)^2)^2 := by ring
    _ ≤ _ := h3
    _ = 4*((a^2+b^2)^2) := by ring
    _ ≤ _ := by linarith only [h2]

theorem spectral_truncated_fourth {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → ℝ) (hm : Measurable T) {d k b : ℝ} (hd : 0 < d) (hk : 0 < k)
    (price : ∀ s, b ≤ s → ∃ m : ℝ, 0 ≤ m ∧
      μ {x | s < T x} ≤ ENNReal.ofReal m ∧
      (0 < m → s*m ≤ m+k*m*log (d/m))) :
    (∫⁻ x in {x | b < T x}, ENNReal.ofReal ((T x)^4) ∂μ) ≤
      ENNReal.ofReal (8*d*exp (-(b-1)/k)*(b^4+24*k^4)) := by
  let S : Set X := {x | b < T x}
  let Y := fun x => max 0 ((T x-b)/k)
  have hS : MeasurableSet S := measurableSet_lt measurable_const hm
  have hY : Measurable Y := measurable_const.max ((hm.sub_const _).div_const _)
  have hPoint (x : X) : S.indicator (fun x => ENNReal.ofReal ((T x)^4)) x ≤
      S.indicator (fun _ => ENNReal.ofReal (8*b^4)) x +
        ENNReal.ofReal (8*k^4)*ENNReal.ofReal ((Y x)^4) := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hTy : T x = b+k*Y x := by
        have hp : b < T x := hx
        unfold Y
        rw [max_eq_right (div_nonneg (by linarith) hk.le)]
        field_simp
        ring
      rw [hTy]
      refine (fourth_add b (k*Y x)).trans_eq ?_
      ring
    · simp only [indicator_of_notMem hx,zero_add,zero_le]
  have hM : μ S ≤ ENNReal.ofReal (d*exp (-(b-1)/k)) := by
    obtain ⟨m,hm₀,hmM,hmP⟩ := price b le_rfl
    exact hmM.trans (ENNReal.ofReal_le_ofReal (SpectralEntropy.spectral_tail hd hm₀ hk hmP))
  have hEY := spectral_excess_fourth μ T hm hd hk price
  rw [← lintegral_indicator hS]
  apply (lintegral_mono hPoint).trans
  have hMc : Measurable (S.indicator (fun _ : X => ENNReal.ofReal (8*b^4))) :=
    measurable_const.indicator hS
  have hMy : Measurable (fun x => ENNReal.ofReal (8*k^4)*ENNReal.ofReal ((Y x)^4)) :=
    measurable_const.mul ((hY.pow_const _).ennreal_ofReal)
  rw [lintegral_add_left hMc,lintegral_indicator hS,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,lintegral_const_mul _ (hY.pow_const _).ennreal_ofReal]
  calc
    _ ≤ ENNReal.ofReal (8*b^4)*ENNReal.ofReal (d*exp (-(b-1)/k)) +
      ENNReal.ofReal (8*k^4)*ENNReal.ofReal (24*d*exp (-(b-1)/k)) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end
end ColdStartV13.VisitOperatorTail
