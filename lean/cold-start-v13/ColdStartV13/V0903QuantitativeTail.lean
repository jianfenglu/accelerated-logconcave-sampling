import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitTerminalProjectionEndpoint
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903QuantitativeTail
open Real MeasureTheory
open ClockScheduledHstarPrice (Data)
open VisitPrecisionAverage (endPoint)
noncomputable section

/-- The entire q^{-577} cap is smaller than 2^L already, rather than
a dimension-dependent factor hidden in the exponentially small tail. -/
theorem qbound {d : ℕ} (D : Data d) : D.q⁻¹^577≤(2:ℝ)^D.L := by
  have ha : 160≤D.A := by have h:=D.hA;omega
  have hk : 2308≤D.k := by
    have h:=D.cut
    have h' := Nat.pow_le_pow_left ha 2
    norm_num at h'
    omega
  have hq := D.frame.q_pos
  have hq₁ : D.q≤1 := by nlinarith [D.frame.q_ceil,sq_nonneg (D.q-1)]
  calc
    _ ≤ D.q⁻¹^(D.k/4) := pow_le_pow_right₀ ((one_le_inv₀ hq).2 hq₁) (by omega)
    _ = (Precision.ε₀ D.A D.k)⁻¹ := by rw [inv_pow];rfl
    _ = (2:ℝ)^D.L := by rw [Precision.ε₀_dyadic D.k16 (show D.k=2^D.s from rfl),inv_inv];rfl

/-- Convert the whole-tree p★+6 window bound to the cap for each of
both entropy projections, before doing the precision integration. -/
theorem cap {d : ℕ} (D : Data d) {I K B : ℝ} (hI : 0≤I) (hK : 0≤K)
    (hB : B≤65536*(D.q⁻¹^577*(1+K)+I)) :
    B≤(2:ℝ)^(20*(D.L:ℝ))*(1+I+K) := by
  have hL : (1:ℝ)≤D.L := by exact_mod_cast D.pars.2.2
  have hZ : 1≤(2:ℝ)^D.L := one_le_pow₀ (by norm_num)
  have hKI : 0≤1+K := by linarith
  have hT : 65536*(D.q⁻¹^577*(1+K)+I)≤65536*((2:ℝ)^D.L)*(1+I+K) := by
    have q := mul_le_mul_of_nonneg_right (qbound D) hKI
    have i := le_mul_of_one_le_left hI hZ
    nlinarith only [q,i]
  refine hB.trans (hT.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [show (65536:ℝ)=(2:ℝ)^(16:ℝ) by norm_num,←rpow_natCast,←rpow_add (by norm_num : (0:ℝ)<2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Up to a 2^16 numerical prefactor from the actual two projections,
the whole-tree rough cap buys the literal p-star boundary price. -/
theorem endpoint {d : ℕ} (D : Data d) {I K B : ℝ} (hI : 0≤I) (hK : 0≤K)
    (hB : B≤65536*(D.q⁻¹^577*(1+K)+I)) :
    2*(1+endPoint D.L)^2*exp (1-100*(D.L:ℝ))*B≤(2:ℝ)^(-4*(D.L:ℝ))*(1+I+K) := by
  have hL : (1:ℝ)≤D.L := by exact_mod_cast D.pars.2.2
  exact VisitTerminalProjectionEndpoint.end_price hL (by positivity) (cap D hI hK hB)

end
end ColdStartV13.V0903QuantitativeTail
#assert_standard_axioms ColdStartV13.V0903QuantitativeTail.qbound
#assert_standard_axioms ColdStartV13.V0903QuantitativeTail.endpoint

#assert_standard_axioms ColdStartV13.V0903QuantitativeTail.cap
