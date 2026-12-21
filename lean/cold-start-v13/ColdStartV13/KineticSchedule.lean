import ColdStartV13.KineticTerminal
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Exact v13 scheduled iteration count and absolute smallness. -/
namespace ColdStartV13.KineticSchedule
open ColdStartV13.KineticTerminal
noncomputable section

/-- The actual scheduled number of iterations meets the prescribed exponent. -/
theorem ceil_schedule {A L ξ : ℝ} (hξ : 0 < ξ) :
    A*L ≤ (Nat.ceil (A*L/ξ):ℝ)*ξ :=
  (div_le_iff₀ hξ).1 (Nat.le_ceil _)

/-- The absolute epsilon cutoff is guaranteed by an explicit positive
lower bound on L. -/
theorem scheduled_tiny {C L ε : ℝ} (hC : 0 ≤ C) (hε : ε = (2:ℝ)^(-L))
    (hL : 2*Real.log (4*(C+262144)) ≤ L*Real.log 2) :
    4*(C+262144)*Real.sqrt ε ≤ 1 := by
  let K := (4:ℝ)*(C+262144)
  have hK : 0 < K := by dsimp [K]; positivity
  have hp : 0 < ε := by rw [hε]; positivity
  have hR : Real.sqrt ε = Real.exp (-L*Real.log 2/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,hε,Real.log_rpow (by norm_num : (0:ℝ)<2)]
    ring_nf
  have hCut : Real.sqrt ε ≤ K⁻¹ := by
    rw [hR,← Real.exp_log hK,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [hL])
  exact (mul_le_mul_of_nonneg_left hCut hK.le).trans_eq (mul_inv_cancel₀ hK.ne')

/-- The same cutoff supplies the kinetic-step smallness ε₀²≤ξ/524288,
rather than requiring a second unrelated smallness assumption. -/
theorem kinetic_step_smallness {ξ ε C : ℝ} (hξ : 0 < ξ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hInv : ξ⁻¹ ≤ ε^(-(1:ℝ)/16))
    (hTiny : 4*(C+262144)*Real.sqrt ε ≤ 1) :
    ε^2 ≤ ξ/524288 := by
  have hS := Real.sqrt_nonneg ε
  have hRoot : Real.sqrt ε ≤ 1/524288 := by
    nlinarith only [hTiny,mul_nonneg hC hS]
  have hPow : ε^2*ε^(-(1:ℝ)/16) ≤ Real.sqrt ε := by
    rw [← Real.rpow_natCast,← Real.rpow_add hε,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hDiv : ε^2/ξ ≤ ε^2*ε^(-(1:ℝ)/16) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hInv (sq_nonneg ε)
  have h : ε^2/ξ ≤ 1/524288 := hDiv.trans (hPow.trans hRoot)
  have hh := (div_le_iff₀ hξ).1 h
  convert hh using 1
  ring

end
end ColdStartV13.KineticSchedule
