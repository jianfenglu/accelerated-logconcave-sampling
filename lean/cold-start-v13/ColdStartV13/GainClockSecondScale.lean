import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The native second-clock budget scales like (ar)^6, not (ar)^4.
The displayed factorization preserves the sharp prefix s^4. -/
namespace ColdStartV13.GainClockSecondScale

noncomputable section

/-- u=ar, b=exp(ar²s), R=sqrt(1−s²), v=‖h‖.
This is the exact scalar budget in the true second-clock theorem. -/
def budget (u r s b R v : ℝ) : ℝ :=
  let m := b*u*s
  let d := 512*u*s/R
  let e := 512*r*u*s/R
  let g := 32*u*v
  let z := 2048*u/R*v
  let A := 2*b^2*(d^2+e^2*m^2)
  let K := m*g
  let D := 2*(m^2*z^2+A*g^2)
  let E := A*K^2
  m^2*K^2+2*E+4*m^2*D

theorem budget_factor {u r s b R v : ℝ} (hR : 0<R) :
    budget u r s b R v =
      (b^4*u^6*s^4*v^2/R^2)*
        (1024*R^2+33554432+5368709120*(1+r^2*b^2*u^2*s^2)) := by
  unfold budget
  dsimp
  field_simp
  ring

/-- A simple dimension-free numerical constant under the local row
normalization. The exact native δ^4 multiplies this budget. -/
theorem budget_le {u r s b R v : ℝ} (hu : 0≤u) (hu1 : u≤1)
    (hr : 0≤r) (hr1 : r≤1) (hs : 0≤s) (hs1 : s≤1)
    (hb : 1≤b) (hR : 0<R) (hR1 : R≤1) :
    budget u r s b R v ≤ (2:ℝ)^34*(b^6*u^6*s^4*v^2/R^2) := by
  rw [budget_factor hR]
  have hb2 : 1≤b^2 := by nlinarith
  have hru0 : 0≤r*u*s := by positivity
  have hru1 : r*u*s≤1 := by
    exact (mul_le_of_le_one_right (mul_nonneg hr hu) hs1).trans
      ((mul_le_of_le_one_right hr hu1).trans hr1)
  have hj : r^2*b^2*u^2*s^2≤b^2 := by
    have H := mul_le_mul_of_nonneg_left (pow_le_one₀ hru0 hru1 (n:=2)) (sq_nonneg b)
    nlinarith [H]
  have hR2 : R^2≤1 := pow_le_one₀ hR.le hR1
  have hc : 1024*R^2+33554432+5368709120*(1+r^2*b^2*u^2*s^2)≤(2:ℝ)^34*b^2 := by
    norm_num
    linarith
  calc
    _ ≤ (b^4*u^6*s^4*v^2/R^2)*((2:ℝ)^34*b^2) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end
end ColdStartV13.GainClockSecondScale
