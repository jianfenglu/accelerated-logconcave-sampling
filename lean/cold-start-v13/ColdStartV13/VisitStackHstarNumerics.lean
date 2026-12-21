import ColdStartV13.VisitStackSameFibre
import ColdStartV13.VisitStackAmbientCount

open Set
open ColdStartV13.Precision ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackWholeNativeDerivative
namespace ColdStartV13.VisitStackHstarNumerics
noncomputable section

/-- There is sufficient smallness to pay the propagated whole-array
feedback *after* paying the real chronological cube cardinality. -/
theorem spare_small {q:ℝ} (hq:0<q) (hq₂:q≤1/2) {A:ℕ} (hA:90≤A):
    priceC q*q^A*(q⁻¹)^3≤(1/128:ℝ):=by
  have hq₁:q≤1:=hq₂.trans (by norm_num)
  have hpow:q^(A-12)≤(1/2:ℝ)^37:=
    (pow_le_pow_of_le_one hq.le hq₁ (by omega : 37≤A-12)).trans
      (pow_le_pow_left₀ hq.le hq₂ 37)
  have hExp:q^A=q^12*q^(A-12):=by rw [←pow_add,show 12+(A-12)=A from by omega]
  have hCancel:(q⁻¹)^12*q^12=1:=by rw [←mul_pow,inv_mul_cancel₀ hq.ne',one_pow]
  calc
    _ = 2^30*((q⁻¹)^12*q^12)*q^(A-12) := by rw [priceC,hExp]; ring
    _ = 2^30*q^(A-12) := by rw [hCancel,mul_one]
    _ ≤ 2^30*(1/2:ℝ)^37 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by norm_num

def commonPrice (q a:ℝ):ℝ:=2^82*a*(q⁻¹)^23

/-- Explicit O_q(a) squared prices for the same original chart,
including the native feedback and the sharp small perturbation needed
to preserve the weighted inverse-transposed root norm. -/
theorem prices {q:ℝ} (hq:0<q) (hq₂:q≤1/2) {A n card:ℕ} (hA:90≤A)
    (hn:(n:ℝ)≤q⁻¹) (hcard:(card:ℝ)≤8*q⁻¹):
    let a:=q^A
    let X:=q⁻¹
    firstC q a n≤commonPrice q a ∧
    secondC q a n card*((2+2*(n:ℝ))*(3/2))^2≤commonPrice q a ∧
    4*(12*priceC q)^2*a≤commonPrice q a ∧
    (21*X^2*a)*((12*priceC q)^2*a)≤1:=by
  intro a X
  let P:=priceC q
  have ha:0≤a:=by dsimp [a];positivity
  have hX:1≤X:=(one_le_inv₀ hq).2 (hq₂.trans (by norm_num))
  have hx:0≤X:=by linarith
  have hP:0≤P:=by unfold P priceC;positivity
  have hN:2*(n:ℝ)+1≤3*X:=by linarith
  have hN':2+2*(n:ℝ)≤4*X:=by linarith
  have hNs:(2+2*(n:ℝ))^2≤(4*X)^2:=pow_le_pow_left₀ (by positivity) hN' 2
  have hNs':((2+2*(n:ℝ))*(3/2))^2≤(6*X)^2:=pow_le_pow_left₀ (by positivity)
    (by nlinarith only [hN']) 2
  have hS:0≤firstC q a n:=by unfold firstC;positivity
  have hFirst:firstC q a n≤1152*P^2*a*X^3:=by
    unfold firstC
    calc
      _ ≤ 24*(3*X)*P^2*a*(4*X)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) (sq_nonneg P)) ha)
          hNs (by positivity) (by positivity)
      _ = _ := by ring
  have hs:0≤P*a*X^3:=by positivity
  have hsmall:P*a*X^3≤(1/128:ℝ):=spare_small hq hq₂ hA
  have hs₂:(P*a*X^3)^2≤(1/128:ℝ)^2:=pow_le_pow_left₀ hs hsmall 2
  have hX5:X^5≤X^6:=pow_le_pow_right₀ hX (by norm_num)
  have hX2:X^2≤X^6:=pow_le_pow_right₀ hX (by norm_num)
  have hFeed:a*(card:ℝ)*(n:ℝ)*firstC q a n≤1:=by
    calc
      _ ≤ a*(8*X)*X*(1152*P^2*a*X^3) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcard ha) hn
          (by positivity) (by positivity)) hFirst hS (by positivity)
      _ = 9216*(P*a)^2*X^5 := by ring
      _ ≤ 9216*(P*a)^2*X^6 := mul_le_mul_of_nonneg_left hX5 (by positivity)
      _ = 9216*(P*a*X^3)^2 := by ring
      _ ≤ 9216*(1/128:ℝ)^2 := mul_le_mul_of_nonneg_left hs₂ (by norm_num)
      _ ≤ 1 := by norm_num
  have hSec:secondC q a n card≤82944*P^2*a*X^3:=by
    have hB:
        162*(P*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n
          ≤162*P^2*a*(2+2*(n:ℝ))^2 := by
      calc
        _ = (162*P^2*a*(2+2*(n:ℝ))^2)*(a*(card:ℝ)*(n:ℝ)*firstC q a n) := by ring
        _ ≤ (162*P^2*a*(2+2*(n:ℝ))^2)*1 := mul_le_mul_of_nonneg_left hFeed (by positivity)
        _ = _ := mul_one _
    have hB':54*P^2*a*(2+2*(n:ℝ))^2+
        162*(P*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n≤216*P^2*a*(4*X)^2:=by
      calc
        _ ≤ 54*P^2*a*(2+2*(n:ℝ))^2+162*P^2*a*(2+2*(n:ℝ))^2 := add_le_add le_rfl hB
        _ = (216*P^2*a)*(2+2*(n:ℝ))^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hNs (by positivity)
    unfold secondC
    change 8*(2*(n:ℝ)+1)*(54*P^2*a*(2+2*(n:ℝ))^2+
      162*(P*a)^2*(card:ℝ)*(n:ℝ)*(2+2*(n:ℝ))^2*firstC q a n)≤_
    calc
      _ ≤ 8*(3*X)*(216*P^2*a*(4*X)^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hN (by norm_num)) hB' (by positivity) (by positivity)
      _ = _ := by ring
  have hPval:P=2^30*X^9:=rfl
  have hCommon:commonPrice q a=2^82*a*X^23:=rfl
  have hXi:X^21≤X^23:=pow_le_pow_right₀ hX (by norm_num)
  have hXj:X^18≤X^23:=pow_le_pow_right₀ hX (by norm_num)
  refine ⟨hFirst.trans ?_,?_,?_,?_⟩
  · rw [hPval,hCommon]
    calc
      _ = (1152*2^60*a)*X^21 := by ring
      _ ≤ (1152*2^60*a)*X^23 := mul_le_mul_of_nonneg_left hXi (by positivity)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (1152:ℝ)*2^60≤2^82) ha) (by positivity)
  · calc
      _ ≤ (82944*P^2*a*X^3)*(6*X)^2 := mul_le_mul hSec hNs' (by positivity) (by positivity)
      _ = (2985984*2^60*a)*X^23 := by rw [hPval];ring
      _ ≤ commonPrice q a := by
        rw [hCommon]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2985984:ℝ)*2^60≤2^82) ha) (by positivity)
  · change 4*(12*P)^2*a≤_
    rw [hPval,hCommon]
    calc
      _ = (576*2^60*a)*X^18 := by ring
      _ ≤ (576*2^60*a)*X^23 := mul_le_mul_of_nonneg_left hXj (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (576:ℝ)*2^60≤2^82) ha) (by positivity)
  · change 21*X^2*a*((12*P)^2*a)≤1
    calc
      _ = 3024*(P*a)^2*X^2 := by ring
      _ ≤ 3024*(P*a)^2*X^6 := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = 3024*(P*a*X^3)^2 := by ring
      _ ≤ 3024*(1/128:ℝ)^2 := mul_le_mul_of_nonneg_left hs₂ (by norm_num)
      _ ≤ 1 := by norm_num
end
end ColdStartV13.VisitStackHstarNumerics
#print axioms ColdStartV13.VisitStackHstarNumerics.prices
