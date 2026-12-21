import ColdStartV13.V0106RefreshWeight
import ColdStartV13.VisitPrecisionAverage
import ColdStartV13.StandardAxiomAudit

/-! The literal coefficient of the endpoint/weight comparison is O(L⁴).
The lower length cutoff permits one universal heat conversion N=4096. -/
namespace ColdStartV13.V0106BracketTariff
open Real VisitPrecisionAverage V0106RefreshWeight
noncomputable section

def cost : ℝ := 2*100^4*exp 11*4097

theorem cost_pos : 0<cost := by unfold cost; positivity

theorem actual (L : ℝ) (hL : 1≤L) :
    ((1+endPoint L)*coeff (endPoint L)/normalization L)*4097≤cost*(1+L)^4 := by
  let M := endPoint L
  have hm : 10≤M := by dsimp [M,endPoint];linarith
  have hm' : 0≤M := by linarith
  have hM : 1+M≤100*(1+L) := by dsimp [M,endPoint];linarith
  have hc : coeff M≤2*(1+M)^3 := by unfold coeff; nlinarith only [hm',sq_nonneg M]
  have hT : 0≤(1+M)*coeff M := by
    unfold coeff
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
  have hn : (normalization L)⁻¹≤exp 11 := by
    simpa only [exp_neg,inv_inv] using inv_anti₀ (exp_pos (-11)) (normalization_lower hL)
  have hp : (1+M)*coeff M≤2*100^4*(1+L)^4 := by
    calc
      _ ≤ (1+M)*(2*(1+M)^3) := mul_le_mul_of_nonneg_left hc (by linarith)
      _ = 2*(1+M)^4 := by ring
      _ ≤ 2*(100*(1+L))^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM _) (by norm_num)
      _ = _ := by ring
  change ((1+M)*coeff M/normalization L)*4097≤_
  rw [div_eq_mul_inv]
  calc
    _ ≤ ((1+M)*coeff M*exp 11)*4097 := by gcongr
    _ ≤ (2*100^4*(1+L)^4*exp 11)*4097 := by gcongr
    _ = _ := by unfold cost; ring

/-- ξ≤1 and b≥1/64 at every supported step. -/
theorem length_charge {ξ b : ℝ} (hξ : ξ≤1) (hb : 1/64≤b) : ξ≤4096*b^2 := by
  nlinarith only [hξ,hb,sq_nonneg (b-1/64)]

end
end ColdStartV13.V0106BracketTariff
#assert_standard_axioms ColdStartV13.V0106BracketTariff.actual
#assert_standard_axioms ColdStartV13.V0106BracketTariff.length_charge
