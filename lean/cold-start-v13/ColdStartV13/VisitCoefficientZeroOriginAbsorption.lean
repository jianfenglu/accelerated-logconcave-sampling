import ColdStartV13.VisitCoefficientPhysicalDyadic
namespace ColdStartV13.VisitCoefficientZeroOriginAbsorption
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.ComparisonTableBounds
open scoped ENNReal
noncomputable section
variable {d:ℕ}

theorem epsilon_le_a (C:Data d): (base C)⁻¹ ≤ C.a:=by
  have A4:4≤C.A:=by have:=C.hA;omega
  have h4:4*C.A≤C.k:=calc
    _=C.A*4:=Nat.mul_comm _ _
    _≤C.A*C.A:=Nat.mul_le_mul_left _ A4
    _=C.A^2:=(pow_two _).symm
    _≤C.k:=C.cut
  have hA:C.A≤C.k/4:=by omega
  have hq:0<C.q:=C.frame.q_pos
  have hA₀:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,hQ,_,_,_,_⟩:=scheduled_row_inputs hA₀ C.k16 rfl C.cut
  have hq1:C.q≤1:=hQ.trans (by norm_num)
  have hε:C.q^(C.k/4)=(base C)⁻¹:=Precision.ε₀_dyadic C.k16 rfl
  rw [←hε]
  exact pow_le_pow_of_le_one hq.le hq1 hA

theorem exact_real (C:Data d):2*((base C)⁻¹)^4≤C.a*((base C)⁻¹)^2:=by
  let ε:ℝ:=(base C)⁻¹
  have D:2≤base C:=by
    unfold base
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) C.pars.2.2
  have d0:0<base C:=lt_of_lt_of_le (by norm_num) D
  have h0:0≤ε:=inv_nonneg.mpr d0.le
  have h2:ε≤1/2:=by simpa only [one_div] using (inv_le_inv₀ d0 (by norm_num:(0:ℝ)<2)).2 D
  have h:2*ε^2≤ε:=by nlinarith only [mul_le_mul_of_nonneg_right h2 h0]
  calc 2*ε^4=(2*ε^2)*ε^2:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (h.trans (epsilon_le_a C)) (sq_nonneg ε)

theorem anchor (C:Data d) (T:ℝ≥0∞) (hT:ENNReal.ofReal ((base C)⁻¹^2)≤T):
    2*ENNReal.ofReal ((base C)⁻¹^4)≤ENNReal.ofReal C.a*T:=by
  calc 2*ENNReal.ofReal ((base C)⁻¹^4)=ENNReal.ofReal (2*((base C)⁻¹)^4):=by
        rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))];norm_num
       _≤ENNReal.ofReal (C.a*((base C)⁻¹)^2):=ENNReal.ofReal_le_ofReal (exact_real C)
       _≤_:=by rw [ENNReal.ofReal_mul C.pars.1.le];exact mul_le_mul_right hT _

/-- The actual additive origin allowance in the manuscript, not an assumed
polynomial lower bound for a new budget. -/
theorem manuscript (C:Data d) (M I ξ K:ℝ≥0∞):
    2*ENNReal.ofReal ((base C)⁻¹^4)≤ENNReal.ofReal C.a*
      (M+I+ξ*K+ENNReal.ofReal ((base C)⁻¹^2)):=by
  apply anchor C
  calc ENNReal.ofReal ((base C)⁻¹^2)=0+ENNReal.ofReal ((base C)⁻¹^2):=(zero_add _).symm
       _≤_:=add_le_add zero_le le_rfl
end
end ColdStartV13.VisitCoefficientZeroOriginAbsorption
#print axioms ColdStartV13.VisitCoefficientZeroOriginAbsorption.anchor
#print axioms ColdStartV13.VisitCoefficientZeroOriginAbsorption.manuscript
