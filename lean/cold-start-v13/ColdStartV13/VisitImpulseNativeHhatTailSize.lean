import ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
import ColdStartV13.VisitImpulseLocalAvPolynomial
import ColdStartV13.VisitImpulseLocalScheduleArithmetic

namespace ColdStartV13.VisitImpulseNativeHhatTailSize
open Set MeasureTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitImpulseLocalAvPolynomial
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthEnds
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The original polynomial coarse tail guard for the Φ⁰ lag × velocity
test. Neither the Φ terminal residual bound nor a radius loss is used. -/
theorem coarse (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    cap C Λ ν ≤ ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν) := by
  let x := C.q⁻¹
  let U := ENNReal.ofReal (x^640)
  let V := ENNReal.ofReal (x^660)
  let K := Data.excess Λ ν
  have hx : 2≤x := two_le C
  have hx1 : 1≤x := (by norm_num : (1:ℝ)≤2).trans hx
  have hb : 1≤base C := one_le_pow₀ (by norm_num)
  have hw : width C≤1 := by
    unfold width
    apply ENNReal.ofReal_le_one.mpr
    exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hb)) (inv_le_one_of_one_le₀ hb)
  have h2 : (2:ℝ≥0∞)≤V := by
    rw [←ENNReal.ofReal_ofNat]
    have hh : (2:ℝ)≤2^660 := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show (1:ℕ)≤660 by decide)
    exact ENNReal.ofReal_le_ofReal (hh.trans (pow_le_pow_left₀ (by norm_num) hx _))
  have h4 : (4:ℝ)≤x^2 := ((by norm_num) : (4:ℝ)≤2^2).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  have hU : 4*U≤V := by
    calc
      _ ≤ ENNReal.ofReal (x^2)*U := mul_le_mul' (by
        rw [←ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal h4) le_rfl
      _ = ENNReal.ofReal (x^642) := by
        unfold U
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hx1 (by decide))
  have hc : coef C≤4*U := by
    unfold coef
    exact (mul_le_mul' le_rfl (add_le_add (local_cap C .lag) (local_cap C .vel))).trans_eq
      (by ring)
  change 2*width C+coef C*K≤V*(1+K)
  rw [mul_add,mul_one]
  exact add_le_add ((mul_le_mul' le_rfl hw).trans (by simpa using h2))
    (mul_le_mul' (hc.trans hU) le_rfl)

theorem weighted (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*cap C Λ ν) ≤
      ENNReal.ofReal (hi*5529600*Real.exp 1)*
        (ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4)*(1+Data.excess Λ ν)) := by
  let x := C.q⁻¹
  let t := (2:ℝ)^(-30*(C.L:ℝ))
  let K := Data.excess Λ ν
  let A := ENNReal.ofReal (hi*5529600*Real.exp 1)
  have hT : 0≤t := by dsimp [t]; positivity
  have hH : 0≤hi := by norm_num [hi]
  have hN : 0≤(5529600:ℝ)*Real.exp 1 := by positivity
  calc
    _≤ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*
        (ENNReal.ofReal (x^660)*(1+K))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (coarse C Λ ν))
    _=A*(ENNReal.ofReal (t*x^660)*(1+K)) := by
      have eA : A=ENNReal.ofReal hi*ENNReal.ofReal (5529600*Real.exp 1):=by
        unfold A
        rw [show hi*5529600*Real.exp 1=hi*(5529600*Real.exp 1) by ring,ENNReal.ofReal_mul hH]
      have eD : ENNReal.ofReal (tailConstant C.L)=ENNReal.ofReal (5529600*Real.exp 1)*ENNReal.ofReal t:=by
        unfold tailConstant
        rw [ENNReal.ofReal_mul hN]
      rw [eA,eD,ENNReal.ofReal_mul hT]
      ring
    _≤_ := mul_le_mul' le_rfl
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (VisitImpulseLocalAvTailAbsorb.dyadic C)) le_rfl)

end
end ColdStartV13.VisitImpulseNativeHhatTailSize
#print axioms ColdStartV13.VisitImpulseNativeHhatTailSize.weighted
