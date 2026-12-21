import ColdStartV13.VisitPrecisionGap
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact precision-to-OU change of variables in Appendix B. -/
namespace ColdStartV13.VisitMomentumClock

open Real MeasureTheory Set Filter
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitPrecisionGap
open scoped ENNReal Topology
noncomputable section

def ouPrecisionClock (c v p : ℝ) : ℝ := spareLogGain c v-spareLogGain c p

def clockSpeed (c p : ℝ) : ℝ := 1/(2*(1+p)^2*spareVariance c p)

theorem ouPrecisionClock_derivative {c v p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) : HasDerivAt (ouPrecisionClock c v) (-clockSpeed c p) p := by
  exact (spare_log_gain_deriv hc₀ hc₁ hp).const_sub _

theorem exact_clock_inverse_jacobian (c p : ℝ) : (clockSpeed c p)⁻¹ = 2*(1+p)^2*spareVariance c p := by
  unfold clockSpeed
  rw [one_div,inv_inv]

theorem clock_speed_bounds {c p v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) (hpv : p ≤ v) :
    0 < clockSpeed c p ∧ (clockSpeed c p)⁻¹ ≤ 8*v^2 := by
  have hv : 0 < v := by linarith
  obtain ⟨hlo,hhi⟩ := spare_variance_bounds hc₀ hc₁ hp
  have hA : 0 < spareVariance c p := by linarith
  have hp0 : 0 ≤ 1+p := by linarith
  refine ⟨by unfold clockSpeed; positivity,?_⟩
  rw [exact_clock_inverse_jacobian c p]
  have hp1 : 1+p ≤ 2*v := by linarith
  calc
    _ ≤ 2*(2*v)^2*1 := by gcongr
    _ = _ := by ring

theorem clock_gain_matches {c v p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) (hpv : p ≤ v) :
    exp (-ouPrecisionClock c v p) = relativeGain c p v := by
  have hp0 : 0 < spareVariance c p := by linarith [(spare_variance_bounds hc₀ hc₁ hp).1]
  have hv0 : 0 < spareVariance c v := by linarith [(spare_variance_bounds hc₀ hc₁ (hp.trans hpv)).1]
  have hc0 : 0 < 1-c := by linarith
  have hsP := sqrt_pos.mpr hp0
  have hsV := sqrt_pos.mpr hv0
  have hsC := sqrt_pos.mpr hc0
  unfold ouPrecisionClock spareLogGain relativeGain
  rw [neg_sub,←log_div (div_pos hsP hsC).ne' (div_pos hsV hsC).ne',
    exp_log (div_pos (div_pos hsP hsC) (div_pos hsV hsC))]
  field_simp

private theorem logGain_strictMono {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) :
    StrictMonoOn (spareLogGain c) (Ici 10) := by
  intro p hp v hv hpv
  have hp' : 0 < 1+p := by have := mem_Ici.mp hp; linarith
  have hv' : 0 < 1+v := by have := mem_Ici.mp hv; linarith
  have hpv' : p/(1+p) < v/(1+v) := by
    apply (div_lt_div_iff₀ hp' hv').2
    nlinarith
  have hU : spareVariance c p < spareVariance c v := sub_lt_sub_right hpv' _
  have hL : 0 < spareVariance c p := by
    linarith [(spare_variance_bounds hc₀ hc₁ (mem_Ici.mp hp)).1]
  have hC : 0 < √(1-c) := sqrt_pos.mpr (by linarith)
  exact log_lt_log (div_pos (sqrt_pos.mpr hL) hC)
    (div_lt_div_of_pos_right (sqrt_lt_sqrt hL.le hU) hC)

theorem clock_antitone_on {c v a b : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) :
    AntitoneOn (ouPrecisionClock c v) (Icc a b) := by
  intro p hp q hq hpq
  exact sub_le_sub_left ((logGain_strictMono hc₀ hc₁).monotoneOn
    (ha.trans hp.1) (ha.trans hq.1) hpq) _

theorem clock_image_positive {c v a b : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hb : a ≤ b) (hbv : b < v) :
    ouPrecisionClock c v '' Icc a b ⊆ Ioi 0 := by
  rintro _ ⟨p,hp,rfl⟩
  exact sub_pos.2 (logGain_strictMono hc₀ hc₁
    (ha.trans hp.1) (ha.trans (hb.trans hbv.le)) (hp.2.trans_lt hbv))

/-- Full nonnegative integral transfer on the physical precision
interval, with the exact Jacobian and a verified universal 8v² bound. -/
theorem clock_lintegral_transfer {c v a b : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hb : a ≤ b) (hbv : b < v) (g : ℝ → ℝ≥0∞) :
    (∫⁻ p in Icc a b, g (ouPrecisionClock c v p)) ≤
      ENNReal.ofReal (8*v^2)*(∫⁻ t in Ioi (0:ℝ), g t) := by
  have hJac :
      (∫⁻ t in ouPrecisionClock c v '' Icc a b, g t) =
        ∫⁻ p in Icc a b, ENNReal.ofReal (clockSpeed c p)*g (ouPrecisionClock c v p) := by
    simpa only [neg_neg] using lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
      (s:=Icc a b) (f:=ouPrecisionClock c v) (f':=fun p => -clockSpeed c p)
      measurableSet_Icc
      (fun p hp => (ouPrecisionClock_derivative hc₀ hc₁ (ha.trans hp.1)).hasDerivWithinAt)
      (clock_antitone_on hc₀ hc₁ ha) g
  have hDom : (∫⁻ p in Icc a b, g (ouPrecisionClock c v p)) ≤
    ∫⁻ p in Icc a b, ENNReal.ofReal (8*v^2)*
      (ENNReal.ofReal (clockSpeed c p)*g (ouPrecisionClock c v p)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    obtain ⟨h0,hB⟩ := clock_speed_bounds hc₀ hc₁ (ha.trans hp.1) (hp.2.trans hbv.le)
    have hm : 1 ≤ (8*v^2)*(clockSpeed c p) := by
      apply (inv_le_iff_one_le_mul₀ h0).mp
      exact hB
    have hAux : (1:ℝ≥0∞) ≤ ENNReal.ofReal (8*v^2)*ENNReal.ofReal (clockSpeed c p) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hm
    rw [←mul_assoc]
    calc
      _ = 1*g (ouPrecisionClock c v p) := (one_mul _).symm
      _ ≤ _ := by gcongr
  refine hDom.trans ?_
  -- The clock map and speed are measurable globally, but g need not
  -- be. Constant pullout for a general lower integral can use the
  -- finite constant (the latter avoids an infinite coefficient).
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←hJac]
  gcongr
  exact clock_image_positive hc₀ hc₁ ha hb hbv

end
end ColdStartV13.VisitMomentumClock
