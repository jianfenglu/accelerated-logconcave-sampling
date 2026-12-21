import ColdStartV13.VisitPostChartAllVisits
namespace ColdStartV13.VisitPostChartDyadicPrice
open MeasureTheory Set
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw
open ColdStartV13.VisitPostChartObservedPhase ColdStartV13.VisitPostChartWhitening
open ColdStartV13.VisitActualSourceScoreFourth
open scoped ENNReal
noncomputable section
theorem scalar {d n:ℕ} {r ξ l h:ℝ} (hr:256≤r) (hm:scalarGaussianFourth≤r) (hn:(n:ℝ)≤r)
    (hd:(d:ℝ)≤r) (hξ:0<ξ) (hx:ξ⁻¹≤r) (hl₀:0≤l) (hl:l≤r) (hh₀:0≤h) (hh:h≤r) :
    price ((d:ℝ)+(n:ℝ)*d) l h (ENNReal.ofReal (rawCap d n ξ))≤ENNReal.ofReal (r^26) := by
  have h1:1≤r:=by linarith
  have h0:0≤r:=by linarith
  have hscalar:=scalarGaussianFourth_nonneg
  have hrat : (1+ξ)/ξ=1+ξ⁻¹ :=by field_simp;ring
  have hdiag:diagCap ξ≤r^2:=by
    unfold diagCap;rw [hrat];nlinarith only [hx,hr,mul_nonneg (sub_nonneg.mpr (show 3≤r by linarith)) h0]
  have hnd : (n:ℝ)*d≤r*r := mul_le_mul hn hd (by positivity) h0
  have hdy:(4:ℝ)*(d:ℝ)^2*scalarGaussianFourth≤r*r^2*r := by gcongr; linarith
  have hphase:phaseCap d ξ≤r^12:=by
    unfold phaseCap
    exact (mul_le_mul (pow_le_pow_left₀ (cap_pos hξ) hdiag 4) hdy (mul_nonneg (by positivity) hscalar) (by positivity)).trans_eq (by ring)
  have htab:((n:ℝ)*d)^2*scalarGaussianFourth≤r^5 :=(mul_le_mul (pow_le_pow_left₀ (by positivity) hnd 2) hm hscalar (by positivity)).trans_eq (by ring)
  have hraw:rawCap d n ξ≤r^13 := by
    unfold rawCap
    have hh1:=htab.trans (pow_le_pow_right₀ h1 (by decide:5≤12))
    calc
      _ ≤ 16*(r^12+r^12):=by gcongr
      _ = 32*r^12 := by ring
      _ ≤ r*r^12 := by gcongr;linarith
      _ = _ :=by ring
  have hdim: (d:ℝ)+(n:ℝ)*d≤r^3 :=by
    have hc:r*r≤r^2 :=(pow_two r).symm.le
    have hd2:=hd.trans (le_self_pow₀ h1 (by decide:2≠0))
    calc
      _ ≤ r^2+r^2:=add_le_add hd2 (hnd.trans hc)
      _ = 2*r^2:=by ring
      _ ≤ r*r^2:=by gcongr;linarith
      _ = _:=by ring
  have hdim2:(((d:ℝ)+(n:ℝ)*d)*l*h)^4≤r^20 :=by
    have hcomp:= mul_le_mul (mul_le_mul hdim hl hl₀ (by positivity)) hh hh₀ (by positivity)
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hl₀) hh₀) hcomp 4).trans_eq (by ring)
  have hr₀:0≤rawCap d n ξ :=by unfold rawCap phaseCap;positivity [scalarGaussianFourth_nonneg]
  unfold price
  rw [←ENNReal.ofReal_add hr₀ (by positivity),←ENNReal.ofReal_mul (by positivity:(0:ℝ)≤16*l^4)]
  apply ENNReal.ofReal_le_ofReal
  have hraw2:=hraw.trans (pow_le_pow_right₀ h1 (by decide:13≤20))
  calc
    _ ≤ 16*r^4*(r^20+r^20):=by gcongr
    _ = 32*r^24:=by ring
    _ ≤ r*r^24:=by gcongr;linarith
    _ = r^25:=by ring
    _ ≤ _:=pow_le_pow_right₀ h1 (by decide)
end
end ColdStartV13.VisitPostChartDyadicPrice
#print axioms ColdStartV13.VisitPostChartDyadicPrice.scalar


