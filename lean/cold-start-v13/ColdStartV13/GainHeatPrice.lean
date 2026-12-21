import ColdStartV13.GainFirstBounds

namespace ColdStartV13.GainHeatPrice

noncomputable section

def rawCoeff (a r t s : ℝ) : ℝ :=
  (2/t^2)*((1+(r*t)^2*a)*((r*t)^2*(64*a/(r*s)^2)) +
    (r*t)^4*(2304*a/(r*s)^4)) + (8*r^4*t^2)*a^3

theorem rawCoeff_eq {a r t s : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) (hs : s ≠ 0) :
    rawCoeff a r t s =
      128*a*(1+a*(r*t)^2)/s^2 + 4608*a*t^2/s^4 + 8*r^4*t^2*a^3 := by
  unfold rawCoeff
  field_simp
  ring

theorem rawCoeff_le {a r t s : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    rawCoeff a r t s ≤ 4872*a/s^4 := by
  rw [rawCoeff_eq hr.ne' ht.ne' hs.ne']
  have hxt : 0 ≤ r*t := by positivity
  have hxt1 : r*t ≤ 1 := (mul_le_mul_of_nonneg_left ht1 hr.le).trans (by simpa using hr1)
  have hq : a*(r*t)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hxt hxt1) ha.le).trans (by simpa using ha1)
  have hA : 128*a*(1+a*(r*t)^2)/s^2 ≤ 256*a/s^4 := by
    have hS : s^4 ≤ s^2 := by
      rw [show s^4 = s^2*s^2 by ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs1) (sq_nonneg s)).trans_eq (mul_one _)
    calc
      _ ≤ (256*a)/s^2 := div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hq ha.le]) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hS
  have hB : 4608*a*t^2/s^4 ≤ 4608*a/s^4 :=
    div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht1) (by positivity : 0 ≤ 4608*a)).trans_eq (mul_one _))
      (by positivity)
  have hC : 8*r^4*t^2*a^3 ≤ 8*a/s^4 := by
    have hRA : r^4*t^2 ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hr.le hr1) (pow_le_one₀ ht.le ht1) (by positivity) zero_le_one).trans_eq (one_mul _)
    have hAA : a^3 ≤ a := by
      rw [show a^3 = a*a^2 by ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le ha1) ha.le).trans_eq (mul_one _)
    calc
      _ ≤ 8*a := by
        rw [mul_assoc 8 (r^4) (t^2),mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul hRA hAA (by positivity) zero_le_one).trans_eq (one_mul _)) (by positivity)
      _ ≤ _ := (le_div_iff₀ (show 0 < s^4 by positivity)).mpr
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs1) (by positivity : 0 ≤ 8*a)).trans_eq (mul_one _))
  calc
    _ ≤ 256*a/s^4+4608*a/s^4+8*a/s^4 := add_le_add (add_le_add hA hB) hC
    _ = _ := by ring

end
end ColdStartV13.GainHeatPrice
