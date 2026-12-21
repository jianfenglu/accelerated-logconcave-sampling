import ColdStartV13.VisitTerminalNativeOrigin
import ColdStartV13.VisitSkewMarkPolynomial
import ColdStartV13.VisitCoefficientPhysicalDyadic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An intentionally coarse absolute q-exponent for the uniform local
clock tail cap. The natural precision schedule still absorbs this
exponent in the true sampled-length density tail. -/
namespace ColdStartV13.VisitImpulseLocalAvPolynomial
open Set MeasureTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitTerminalCrudeBill ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitScheduledInverseScore
open scoped ENNReal
noncomputable section
variable {d:ℕ}

theorem two_le (C:Data d): (2:ℝ)≤C.q⁻¹ :=by
  have hA:90≤C.A:=by have := C.hA;omega
  have hq:C.q≤1/2:=(ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut).2.2.1.trans (by norm_num)
  have hInv := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) C.frame.q_pos).2 hq
  norm_num at hInv
  exact hInv

theorem skew_poly (C:Data d): VisitSkewMarkPolynomial.P C.q≤C.q⁻¹^300:=by
  let x:=C.q⁻¹
  have hx:2≤x:=two_le C
  have hx₁:1≤x:=(by norm_num : (1:ℝ)≤2).trans hx
  have hE:=Real.exp_one_lt_three
  have hc:VisitSkewMarkPolynomial.skewC≤(2:ℝ)^28:=by
    unfold VisitSkewMarkPolynomial.skewC
    norm_num
    linarith only [hE]
  have hcx:VisitSkewMarkPolynomial.skewC≤x^28:=
    hc.trans (pow_le_pow_left₀ (by norm_num) hx _)
  have hcp:0≤VisitSkewMarkPolynomial.skewC:=by unfold VisitSkewMarkPolynomial.skewC; positivity
  have h300:(300:ℝ)≤x^9:=(by norm_num : (300:ℝ)≤2^9).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  unfold VisitSkewMarkPolynomial.P
  change 300*VisitSkewMarkPolynomial.skewC^7*x^63≤x^300
  calc
    _≤x^9*(x^28)^7*x^63:=mul_le_mul_of_nonneg_right
      (mul_le_mul h300 (pow_le_pow_left₀ hcp hcx _) (by positivity) (by positivity)) (by positivity)
    _=x^268:=by ring
    _≤_:=pow_le_pow_right₀ hx₁ (by decide)

theorem lag_poly (C:Data d):12*priceC C.q≤C.q⁻¹^300:=by
  let x:=C.q⁻¹
  have hx:2≤x:=two_le C
  have hx₁:1≤x:=(by norm_num : (1:ℝ)≤2).trans hx
  have hC:(12:ℝ)*2^30≤x^34:=(by norm_num : (12:ℝ)*2^30≤2^34).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  calc
    _=(12*2^30)*x^9:=by unfold priceC x; ring
    _≤x^34*x^9:=mul_le_mul_of_nonneg_right hC (by positivity)
    _=x^43:=by ring
    _≤_:=pow_le_pow_right₀ hx₁ (by decide)

theorem local_cap (C:Data d) (f:Field) : localCap C f≤ENNReal.ofReal (C.q⁻¹^640) :=by
  let x:=C.q⁻¹
  let K:=ENNReal.ofReal (x^614)
  have hx:2≤x:=two_le C
  have hx₁:1≤x:=(by norm_num : (1:ℝ)≤2).trans hx
  have hx₀:0≤x:=by linarith
  have ha:C.a≤1:=C.pars.2.1
  have ha₀:0≤C.a:=C.pars.1.le
  have hcap:1+cap C+3≤x^10:=by
    have h3:1≤x^3:=one_le_pow₀ hx₁
    have h7:(124:ℝ)≤x^7:=(by norm_num : (124:ℝ)≤2^7).trans (pow_le_pow_left₀ (by norm_num) hx _)
    change 1+120*x^3+3≤x^10
    calc
      _≤124*x^3:=by linarith [h3]
      _≤x^7*x^3:=mul_le_mul_of_nonneg_right h7 (by positivity)
      _=_:=by ring
  have hs(qMark:ℝ)(hq0:0≤qMark)(hq:qMark≤x^300):
      ENNReal.ofReal (VisitCoefficientScaledPricing.scale qMark C.a (cap C) (2*1))≤K:=by
    have h4:(16:ℝ)≤x^4:=(by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_left₀ (by norm_num) hx _)
    apply ENNReal.ofReal_le_ofReal
    calc
      _=16*qMark^2*(1+cap C+3)*C.a:=by unfold VisitCoefficientScaledPricing.scale; ring
      _≤x^4*(x^300)^2*x^10*1:=mul_le_mul
        (mul_le_mul (mul_le_mul h4 (pow_le_pow_left₀ hq0 hq 2) (by positivity) (by positivity))
          hcap (by unfold cap; positivity) (by positivity))
        ha ha₀ (by positivity)
      _=x^614:=by ring
  have hb:bareC C 1≤K:=by
    have hbase:(4:ℝ)*10000^2≤x^29:=(by norm_num : (4:ℝ)*10000^2≤2^29).trans
      (pow_le_pow_left₀ (by norm_num) hx _)
    apply ENNReal.ofReal_le_ofReal
    change (10000*x^8)^2*C.a*(2*1)^2≤x^614
    calc
      _=(4*10000^2)*x^16*C.a:=by ring
      _≤x^29*x^16*1:=mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity)) ha ha₀ (by positivity)
      _=x^45:=by ring
      _≤_:=pow_le_pow_right₀ hx₁ (by decide)
  have hlag:=hs (12*priceC C.q) (by unfold priceC; positivity) (lag_poly C)
  have hvel:=hs (VisitSkewMarkPolynomial.P C.q)
    (by unfold VisitSkewMarkPolynomial.P VisitSkewMarkPolynomial.skewC; positivity) (skew_poly C)
  have hBig:3*(K+5*K)≤ENNReal.ofReal (x^640):=by
    have h18:(18:ℝ)≤x^5:=(by norm_num : (18:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) hx _)
    calc
      _=18*K:=by ring
      _≤ENNReal.ofReal (x^5)*K:=by
        exact mul_le_mul' (by rw [←ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal h18) le_rfl
      _=ENNReal.ofReal (x^619):=by
        unfold K
        rw [←ENNReal.ofReal_mul (pow_nonneg hx₀ _)]
        congr 1
        ring
      _≤_:=ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hx₁ (by decide))
  unfold localCap mulC
  have hMul:K≤5*K:=by
    simpa only [one_mul] using (mul_le_mul' (by norm_num : (1:ℝ≥0∞)≤5) (le_refl K))
  cases f
  · exact (mul_le_mul' le_rfl (add_le_add hb (hlag.trans hMul))).trans hBig
  · exact (mul_le_mul' le_rfl (add_le_add hb (mul_le_mul' le_rfl hvel))).trans hBig
  · exact hb.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hx₁ (by decide : 614≤640)))

end
end ColdStartV13.VisitImpulseLocalAvPolynomial
#print axioms ColdStartV13.VisitImpulseLocalAvPolynomial.local_cap
