import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledHstarPrice

/-! Polynomial domination of the exact chronological Hilbert factor.
Only the original depth and the original scheduled q are used. -/
namespace ColdStartV13.V0808GainBookTariffScale
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

private theorem k_le_qInv (C : Data d) : (C.k:ℝ)≤C.q⁻¹ := by
  have hK : (16:ℝ)≤C.k := by exact_mod_cast C.k16
  have hk : (1:ℝ)≤C.k := (by norm_num : (1:ℝ)≤16).trans hK
  have ha : 1≤C.A := by have := C.hA; omega
  have z : 1≤C.A*4*C.k :=
    (by decide : 1≤1*1*16).trans
      (Nat.mul_le_mul (Nat.mul_le_mul ha (by decide : 1≤4)) C.k16)
  dsimp [Data.q,Precision.q,Precision.n,Precision.M₀]
  rw [inv_inv]
  push_cast
  simp only [←pow_mul]
  exact le_self_pow₀ hk (by omega)

theorem actual (C : Data d) (n : ℕ) (hn : n≤C.k) :
    ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2) ≤ ENNReal.ofReal (C.q⁻¹^11) := by
  let x := C.q⁻¹
  have hK := k_le_qInv C
  have hx : 2≤x := (show (2:ℝ)≤C.k by
    exact_mod_cast (show 2≤C.k from (by norm_num : 2≤16).trans C.k16)).trans hK
  have hnx : (n:ℝ)≤x := (show (n:ℝ)≤C.k by exact_mod_cast hn).trans hK
  have hA : 3*(n:ℝ)+2≤4*x := by linarith only [hx,hnx]
  have hB : 2*(2+2*(n:ℝ))≤6*x := by linarith only [hx,hnx]
  have h144 : (144:ℝ)≤x^8 :=
    (by norm_num : (144:ℝ)≤2^8).trans (pow_le_pow_left₀ (by norm_num) hx _)
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤(4*x)*(6*x)^2 := mul_le_mul hA (pow_le_pow_left₀ (by positivity) hB 2)
      (sq_nonneg _) (by dsimp [x]; positivity)
    _=144*x^3 := by ring
    _≤x^8*x^3 := mul_le_mul_of_nonneg_right h144 (by dsimp [x]; positivity)
    _=x^11 := by ring

#assert_standard_axioms ColdStartV13.V0808GainBookTariffScale.actual
end
end ColdStartV13.V0808GainBookTariffScale
