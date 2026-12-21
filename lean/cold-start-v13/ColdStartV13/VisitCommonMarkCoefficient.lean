import ColdStartV13.VisitScheduledInverseScore
import ColdStartV13.VisitSkewMarkPolynomial
namespace ColdStartV13.VisitCommonMarkCoefficient
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.VisitScheduledInverseScore
noncomputable section
def C (q : ℝ) := (10^12+300*VisitSkewMarkPolynomial.skewC^7)*(q⁻¹)^63
theorem scheduled_common_mark_coefficient {B K s : ℕ} (hB : 90≤B) (hK : 16≤K)
    (hdy : K=2^s) (hCut : B^2≤K) {r : ℝ} (_hr : 0<r) (hr1 : r≤1) :
    let p := s*B
    let q := Precision.q B K
    8*rowBound p q+4*r≤C q ∧ 1024*r*(q⁻¹)^8≤C q ∧ 257*r*q⁻¹≤C q ∧
    2+1792*(q⁻¹)^5≤C q ∧ 12*priceC q≤C q ∧ VisitSkewMarkPolynomial.P q≤C q ∧
    1000000000*(q⁻¹)^16≤C q ∧ 14680064*(q⁻¹)^5≤C q := by
  intro p q
  obtain ⟨hi,_,hrow⟩ := actual_velocity_prefactors hB hK hdy hCut
  have hqp : 0<q := Precision.q_pos (by omega)
  have h0 : 0≤VisitSkewMarkPolynomial.skewC := by unfold VisitSkewMarkPolynomial.skewC;positivity
  have h1 : 1≤(q⁻¹)^63 := one_le_pow₀ hi
  have h9 (n : ℕ) (hn : n≤63) : (q⁻¹)^n≤(q⁻¹)^63 := pow_le_pow_right₀ hi hn
  have ht : 10^12*(q⁻¹)^63≤C q := by unfold C;gcongr;exact le_add_of_nonneg_right (by positivity)
  have hscalar (k : ℝ) (_hk : 0≤k) (hl : k≤10^12) (n : ℕ) (hn : n≤63) : k*(q⁻¹)^n≤C q :=
    (mul_le_mul hl (h9 n hn) (by positivity) (by norm_num)).trans ht
  refine ⟨?_,?_,?_,?_,?_,?_,hscalar _ (by norm_num) (by norm_num) _ (by decide),hscalar _ (by norm_num) (by norm_num) _ (by decide)⟩
  · apply le_trans _ ht
    nlinarith only [hrow,hr1,h1,h9 5 (by decide)]
  · apply le_trans _ (hscalar 1024 (by norm_num) (by norm_num) 8 (by decide))
    gcongr
    exact mul_le_of_le_one_right (by norm_num) hr1
  · apply le_trans _ (hscalar 257 (by norm_num) (by norm_num) 1 (by decide))
    simp only [pow_one]
    gcongr
    exact mul_le_of_le_one_right (by norm_num) hr1
  · apply le_trans _ ht
    nlinarith only [h1,h9 5 (by decide)]
  · unfold priceC
    calc
      _=(12*2^30)*(q⁻¹)^9 := by ring
      _≤_ := hscalar _ (by norm_num) (by norm_num) _ (by decide)
  · unfold C VisitSkewMarkPolynomial.P
    gcongr
    linarith
end
end ColdStartV13.VisitCommonMarkCoefficient
#print axioms ColdStartV13.VisitCommonMarkCoefficient.scheduled_common_mark_coefficient
