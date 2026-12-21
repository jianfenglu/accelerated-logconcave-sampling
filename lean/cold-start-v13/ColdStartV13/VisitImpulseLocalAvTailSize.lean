import ColdStartV13.VisitImpulseLocalHessianBracketCap
import ColdStartV13.VisitImpulseLocalClockPointCap
import ColdStartV13.VisitImpulseLocalClockFixedLengthCap
import ColdStartV13.VisitImpulseLocalScheduleArithmetic
import ColdStartV13.VisitImpulseLocalAvPolynomial
import ColdStartV13.VisitImpulseClockLengthPrice
import ColdStartV13.VisitCoefficientActualInitialOrigin

/-! Calibrate the actual native local sampled-length tail to the
manuscript precision schedule. The explicit coarse q exponent is well
inside the exact verified dyadic tail. -/
namespace ColdStartV13.VisitImpulseLocalAvTailSize
open Set MeasureTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitImpulseLocalAvPolynomial
open ColdStartV13.VisitImpulseLocalHessianBracketCap ColdStartV13.VisitImpulseLocalClockPointCap
open ColdStartV13.VisitImpulseLocalClockFixedLengthCap
open ColdStartV13.VisitLengthEnds ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section
variable {d:ℕ}

theorem bits (C:Data d):(C.L:ℝ)≤C.q⁻¹^3:=by
  have hA:1≤C.A:=by have := C.hA;omega
  have hk0:C.k≠0:=by have := C.k16;omega
  have hkn:C.k≤C.n:=
    (Nat.le_self_pow (by omega : C.A≠0) C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hkb:C.k≤C.n^C.k:=hkn.trans (Nat.le_self_pow hk0 C.n)
  unfold ClockScheduledHstarPrice.Data.q Precision.q
  rw [inv_inv,←Nat.cast_pow]
  exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut).trans (Nat.pow_le_pow_left hkb 3)

theorem multiplier_le (C:Data d):multiplier C≤ENNReal.ofReal (C.q⁻¹^640):=by
  let x:=C.q⁻¹
  have hx:2≤x:=two_le C
  have hx₁:1≤x:=(by norm_num : (1:ℝ)≤2).trans hx
  have h300:(300:ℝ)≤x^9:=(by norm_num : (300:ℝ)≤2^9).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  unfold multiplier
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  calc
    _≤3*(100*x^3):=mul_le_mul Real.exp_one_lt_three.le
      (mul_le_mul_of_nonneg_left (bits C) (by norm_num)) (by positivity) (by norm_num)
    _=300*x^3:=by ring
    _≤x^9*x^3:=mul_le_mul_of_nonneg_right h300 (by positivity)
    _=x^12:=by ring
    _≤_:=pow_le_pow_right₀ hx₁ (by decide)

theorem coarse (C:Data d) (Λ:Measure (V (Fin d)×V (Fin d))) (ν:Measure (V (Fin d))):
    bound C Λ ν≤ENNReal.ofReal (C.q⁻¹^660)*(1+ClockScheduledHstarPrice.Data.excess Λ ν):=by
  let x:=C.q⁻¹
  let X:=ENNReal.ofReal (x^640)
  let Y:=ENNReal.ofReal (x^660)
  let K:=ClockScheduledHstarPrice.Data.excess Λ ν
  have hx:2≤x:=two_le C
  have hx₁:1≤x:=(by norm_num : (1:ℝ)≤2).trans hx
  have hb:1≤base C:=one_le_pow₀ (by norm_num)
  have hε:(base C)⁻¹≤1:=inv_le_one_of_one_le₀ hb
  have h4:ENNReal.ofReal ((base C)⁻¹^4)≤1:=by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by unfold base;positivity) hε)
  have hB(f:VisitCoefficientLocalBarePoint.Field):budget C Λ ν f≤2+4*X*K:=by
    unfold budget
    calc
      _≤2*1+4*X*K:=add_le_add (mul_le_mul' le_rfl h4)
        (mul_le_mul' (mul_le_mul' le_rfl (local_cap C f)) le_rfl)
      _=_:=by rw [mul_one]
  have ha:ENNReal.ofReal C.a≤1:=ENNReal.ofReal_le_one.mpr C.pars.2.1
  have hbnd:(4:ℝ≥0∞)≤Y:=by
    rw [←ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    calc
      (4:ℝ)=(2:ℝ)^2:=by norm_num
      _≤x^2:=pow_le_pow_left₀ (by norm_num) hx _
      _≤x^660:=pow_le_pow_right₀ hx₁ (by decide)
  have hX:10*X≤Y:=by
    have h10:(10:ℝ)≤x^4:=(by norm_num : (10:ℝ)≤2^4).trans (pow_le_pow_left₀ (by norm_num) hx _)
    calc
      _≤ENNReal.ofReal (x^4)*X:=mul_le_mul' (by rw [←ENNReal.ofReal_ofNat];exact ENNReal.ofReal_le_ofReal h10) le_rfl
      _=ENNReal.ofReal (x^644):=by
        unfold X
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _≤_:=ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hx₁ (by decide))
  unfold bound
  calc
    _≤2*(1*(X*K))+(2+4*X*K)+(2+4*X*K):=add_le_add
      (add_le_add (mul_le_mul' le_rfl (mul_le_mul' ha (mul_le_mul' (multiplier_le C) le_rfl))) (hB .residual)) (hB .vel)
    _=4+(10*X)*K:=by ring
    _≤Y+Y*K:=add_le_add hbnd (mul_le_mul' hX le_rfl)
    _=_:=by rw [mul_add,mul_one]


end
end ColdStartV13.VisitImpulseLocalAvTailSize
#print axioms ColdStartV13.VisitImpulseLocalAvTailSize.coarse
#print axioms ColdStartV13.VisitImpulseLocalAvTailSize.steps_growth
