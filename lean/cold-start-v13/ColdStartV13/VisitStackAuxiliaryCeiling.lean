import ColdStartV13.VisitCoefficientLocalPolynomial
import ColdStartV13.VisitClockMarkPolynomial

namespace ColdStartV13.VisitStackAuxiliaryCeiling
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.VisitCoefficientLocalPolynomial
noncomputable section
variable {d : ℕ}

/-- The two signed fitted rows and the tested output force fit into the
same original local bare budget. The extra numerical factor is paid
by q≤1/2 and not by increasing the precision exponent or bank size. -/
theorem bare_square (C : Data d) : (10*(1+4*rowBound C.p C.q))^2≤bareP C := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hq := C.frame.q_pos
  have hq' : C.q≤1/2 := (scheduled_row_inputs hA C.k16 (s:=C.s) rfl C.cut).2.2.1
  have h2 : 2≤C.q⁻¹ := by
    have hh := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) hq).2 hq'
    norm_num at hh
    exact hh
  obtain ⟨hi,_,hrow⟩ := actual_velocity_prefactors hA C.k16 (s:=C.s) rfl C.cut
  change rowBound C.p C.q≤896*C.q⁻¹^5 at hrow
  have h5 : 1≤C.q⁻¹^5 := one_le_pow₀ (by exact hi)
  have h3 : (8:ℝ)≤C.q⁻¹^3 := by
    simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 3
  have h₅₈ : 8*C.q⁻¹^5≤C.q⁻¹^8 := calc
    _ ≤ C.q⁻¹^3*C.q⁻¹^5 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring
  unfold bareP
  apply pow_le_pow_left₀ (by unfold rowBound; positivity) _ 2
  calc
    _ ≤ (35850:ℝ)*C.q⁻¹^5 := by linarith only [hrow,h5]
    _ ≤ 10000*(8*C.q⁻¹^5) := by linarith only [show 0≤C.q⁻¹^5 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅₈ (by norm_num)
end
end ColdStartV13.VisitStackAuxiliaryCeiling
#print axioms ColdStartV13.VisitStackAuxiliaryCeiling.bare_square
