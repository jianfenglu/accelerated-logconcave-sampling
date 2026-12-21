import ColdStartV13.VisitPrecisionAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ColdStartV13.VisitTerminalProjectionPrecisionAverage

open MeasureTheory Real Set
open ColdStartV13.VisitPrecisionAverage
noncomputable section

def weight (p : ℝ) : ℝ := exp (-p) * (2*(1+p)^2)
def slope (p : ℝ) : ℝ := exp (-p) * (4*(1+p)-2*(1+p)^2)

theorem weight_derivative (p : ℝ) : HasDerivAt weight (slope p) p := by
  have h₀ := (hasDerivAt_id p).neg.exp
  have h₁ := ((hasDerivAt_id p).const_add 1).pow 2
  have h₂ := h₀.mul (h₁.const_mul 2)
  have hFun : (fun x : ℝ => exp ((-id) x)) * (fun x => 2*((fun y : ℝ => 1+id y)^2) x) = weight := rfl
  rw [hFun] at h₂
  convert h₂ using 1
  norm_num [slope]
  ring

/-- The shared precision derivative consumes the two projected momentum
defects at once. Only the upper end contributes a positive boundary;
the lower end uses the nonnegativity of the original two entropy losses. -/
theorem average_dissipation (D dD F : ℝ→ℝ) {L B : ℝ} (hL : 1≤L)
    (hD : Continuous D)
    (hderiv : ∀ p ∈ Ioo 10 (endPoint L), HasDerivAt D (dD p) p)
    (hdD : IntervalIntegrable dD volume 10 (endPoint L))
    (hD₀ : ∀ p ∈ Icc 10 (endPoint L), 0≤D p)
    (hB : 0≤B) (hEnd : D (endPoint L)≤B)
    (hF : ∀ p ∈ Icc 10 (endPoint L), F p = 2*(1+p)^2*dD p) :
    average L F ≤ 2*(1+endPoint L)^2*
      (average L D + exp (1-100*L)*B) := by
  let M := endPoint L
  let K : ℝ := 2*(1+M)^2
  have hM : 10≤M := by dsimp [M,endPoint]; linarith
  have hK : 0≤K := mul_nonneg (by norm_num) (sq_nonneg _)
  have hN : 0 < normalization L := normalization_pos hL
  have hw : Continuous weight := by unfold weight; fun_prop
  have hs : Continuous slope := by unfold slope; fun_prop
  have hb : (∫ p in (10:ℝ)..M, weight p*dD p) =
      weight M*D M-weight 10*D 10-∫ p in (10:ℝ)..M, slope p*D p := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hw.continuousOn hD.continuousOn (fun p _ => weight_derivative p) _ (hs.intervalIntegrable _ _) hdD
    intro p hp
    change p ∈ Ioo (min 10 M) (max 10 M) at hp
    rw [min_eq_left hM,max_eq_right hM] at hp
    exact hderiv p hp
  have hF' : (∫ p in (10:ℝ)..M, exp (-p)*F p) = ∫ p in (10:ℝ)..M, weight p*dD p := by
    apply intervalIntegral.integral_congr
    intro p hp
    have hpp : p ∈ Icc 10 M := by simpa only [uIcc_of_le hM] using hp
    change exp (-p)*F p=weight p*dD p
    rw [hF p hpp]
    simp only [weight,mul_assoc]
  have hstart : 0≤weight 10*D 10 := by
    apply mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _)))
    exact hD₀ 10 ⟨le_rfl,hM⟩
  have hmass : -(∫ p in (10:ℝ)..M, slope p*D p) ≤ K*(∫ p in (10:ℝ)..M, exp (-p)*D p) := by
    rw [← intervalIntegral.integral_neg,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hM
    · exact (hs.mul hD).neg.intervalIntegrable _ _
    · exact ((continuous_neg.rexp.mul hD).const_mul K).intervalIntegrable _ _
    intro p hp
    have hpl : 0≤1+p := by linarith [hp.1]
    have hpu : 1+p≤1+M := by linarith [hp.2]
    have hsquare : (1+p)^2≤(1+M)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hpu) (show 0≤(1+M)+(1+p) by linarith)]
    have hh : 2*(1+p)^2-4*(1+p)≤K := by dsimp [K]; linarith
    have h₁ := mul_le_mul_of_nonneg_left hh (exp_pos (-p)).le
    have h₂ := mul_le_mul_of_nonneg_right h₁ (hD₀ p hp)
    calc
      -(slope p*D p) = (exp (-p)*(2*(1+p)^2-4*(1+p)))*D p := by unfold slope; ring
      _ ≤ (exp (-p)*K)*D p := h₂
      _ = K*(exp (-p)*D p) := by ring
  have hend : weight M*D M≤K*(exp (-M)*B) := by
    unfold weight
    change (exp (-M)*K)*D M≤K*(exp (-M)*B)
    rw [mul_comm (exp (-M)) K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnd (exp_pos _).le) hK
  have hraw : (∫ p in (10:ℝ)..M, exp (-p)*F p) ≤
      K*(exp (-M)*B)+K*(∫ p in (10:ℝ)..M, exp (-p)*D p) := by
    rw [hF',hb]
    linarith
  have htail : exp (-M)/normalization L ≤ exp (1-100*L) := by
    apply (div_le_iff₀ hN).mpr
    have hnorm := normalization_lower hL
    calc
      _ = exp (1-100*L)*exp (-11) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [M,endPoint]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (exp_pos _).le
  change (∫ p in (10:ℝ)..M, exp (-p)*F p)/normalization L ≤
    K*((∫ p in (10:ℝ)..M, exp (-p)*D p)/normalization L+exp (1-100*L)*B)
  calc
    _ ≤ (K*(exp (-M)*B)+K*(∫ p in (10:ℝ)..M, exp (-p)*D p))/normalization L :=
      div_le_div_of_nonneg_right hraw hN.le
    _ = K*((∫ p in (10:ℝ)..M, exp (-p)*D p)/normalization L+(exp (-M)/normalization L)*B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right htail hB)) hK

#print axioms average_dissipation
end
end ColdStartV13.VisitTerminalProjectionPrecisionAverage
