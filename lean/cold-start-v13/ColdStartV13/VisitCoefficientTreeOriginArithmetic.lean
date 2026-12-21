import ColdStartV13.VisitCoefficientZeroOriginAbsorption
namespace ColdStartV13.VisitCoefficientTreeOriginArithmetic
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.ComparisonTableBounds
open scoped ENNReal
noncomputable section
variable {d:ℕ}

/-- The loss of one dyadic power pays the actual q⁻¹ bound on the
number of nodes in the scheduled entropy tree. No law or fitted premise. -/
theorem one_lost_power (C:Data d):
    ENNReal.ofReal C.q⁻¹*ENNReal.ofReal ((base C)⁻¹^5)≤
      ENNReal.ofReal ((base C)⁻¹^4):=by
  let ε:ℝ:=(base C)⁻¹
  have hA:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,hq,hQ,_,_,_,_⟩:=scheduled_row_inputs hA C.k16 rfl C.cut
  have hq':0<C.q:=hq
  have hq1:C.q≤1:=hQ.trans (by norm_num)
  have hεq:ε≤C.q:=by
    have he:C.q^(C.k/4)=ε:=Precision.ε₀_dyadic C.k16 rfl
    rw [←he]
    simpa only [pow_one] using pow_le_pow_of_le_one hq'.le hq1
      (show 1≤C.k/4 by have:=C.k16;omega)
  have hProduct:C.q⁻¹*ε≤1:=
    (mul_le_mul_of_nonneg_left hεq (inv_nonneg.mpr hq'.le)).trans_eq (inv_mul_cancel₀ hq'.ne')
  have hReal:C.q⁻¹*ε^5≤ε^4:=calc
    _=(C.q⁻¹*ε)*ε^4:=by rw [pow_succ];ring
    _≤1*ε^4:=mul_le_mul_of_nonneg_right hProduct (by positivity)
    _=_:=one_mul _
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hq'.le)]
  exact ENNReal.ofReal_le_ofReal hReal

theorem actual (C:Data d) (M I ξ K:ℝ≥0∞):
    2*ENNReal.ofReal C.q⁻¹*ENNReal.ofReal ((base C)⁻¹^5)≤
      ENNReal.ofReal C.a*(M+I+ξ*K+ENNReal.ofReal ((base C)⁻¹^2)):=by
  rw [mul_assoc]
  exact (mul_le_mul_right (one_lost_power C) 2).trans
    (VisitCoefficientZeroOriginAbsorption.manuscript C M I ξ K)
end
end ColdStartV13.VisitCoefficientTreeOriginArithmetic
#print axioms ColdStartV13.VisitCoefficientTreeOriginArithmetic.one_lost_power
#print axioms ColdStartV13.VisitCoefficientTreeOriginArithmetic.actual
