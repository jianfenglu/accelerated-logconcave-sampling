import ColdStartV13.VisitTerminalRoughLagPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice
open ColdStartV13.ClockScheduledHstarPrice
noncomputable section

/-- The literal grid radius controls its own cutoff. -/
theorem k_le_qInv {d : ℕ} (C : Data d) : (C.k:ℝ)≤C.q⁻¹ := by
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

theorem qInv_ge_sixteen {d : ℕ} (C : Data d) : 16≤C.q⁻¹ :=
  (show (16:ℝ)≤C.k by exact_mod_cast C.k16).trans (k_le_qInv C)

theorem actual {v n k a : ℝ} (hv : 16≤v) (hn₀ : 0≤n) (hn : n≤v)
    (_hk₀ : 0≤k) (hk : k≤v) (ha₀ : 0≤a) (ha : a≤v^2) :
    2*a*(3*max 1 ((4*(k+1))*((1+9*(n+1))*(1+(1/2:ℝ)))))^2≤v^23 := by
  have hv₀ : 0≤v := by linarith
  have hV : 1≤v := by linarith
  let B := max 1 ((4*(k+1))*((1+9*(n+1))*(1+(1/2:ℝ))))
  have hR : 4*(k+1)≤6*v := by linarith
  have hD : (1+9*(n+1))*(1+(1/2:ℝ))≤21*v := by linarith
  have hD₀ : 0≤(1+9*(n+1))*(1+(1/2:ℝ)) := by positivity
  have hB : B≤126*v^2 := by
    apply max_le
    · have h := one_le_pow₀ hV (n:=2)
      linarith
    · exact (mul_le_mul hR hD hD₀ (by positivity)).trans_eq (by ring)
  have hk₂ : 378≤v^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) hv 3
    norm_num at h
    linarith
  have hB' : 3*B≤v^5 := calc
    _ ≤ 378*v^2 := by linarith
    _ ≤ v^3*v^2 := mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _)
    _ = v^5 := by ring
  have hB₀ : 0≤B := zero_le_one.trans (le_max_left _ _)
  change 2*a*(3*B)^2≤_
  calc
    _ ≤ v*v^2*(v^5)^2 := by (gcongr; linarith)
    _ = v^13 := by ring
    _ ≤ v^23 := pow_le_pow_right₀ hV (by decide)

end
end ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice.k_le_qInv
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice.qInv_ge_sixteen
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice.actual
