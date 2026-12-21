import ColdStartV13.ScoreAlgebra
import ColdStartV13.StandardAxiomAudit

/-! The two remaining path inequalities enter through a single signed
physical-pair discrepancy. Neither the present nor the outgoing relative
entropy appears in that discrepancy (only the independently controlled
heat production G does). -/
namespace ColdStartV13.V0106PaidPairDrop
open ScoreAlgebra
noncomputable section

def tariff (α : ℝ) := α/16777216

/-- Recover the signed-pair receipt separately from the projection and
gain/time statements, with the *same* maximum M and endpoint change D. -/
theorem receipt {α M D Q C C' R G ε eP eB T : ℝ} (ha : 0≤α)
    (hP : D-M/8-eP≤C'-C) (hB : α*M/2-eB≤α*D-Q)
    (hprice : α*eP+eB≤(R+G+ε^2)/16+tariff α*T) :
    Q-α*(C'-C)≤ -(3*α/8)*M+(R+G+ε^2)/16+tariff α*T := by
  nlinarith only [mul_le_mul_of_nonneg_left hP ha,hB,hprice]

theorem actual {H H' A R R' C C' M α I Z Q F ε : ℝ} (ha : 0≤α) (ha₁ : α≤1)
    (hH : 0≤H) (hI : 0≤I) (hZ : 0≤Z) (hM : 0≤M)
    (hR : R=I/131072+Z) (hR' : 0≤R') (hheat : R'≤A-H')
    (hagg : A-H≤Q+tariff α*(M+I+Z+ε^2))
    (hpressure : F≤tariff α*(M+I+Z+ε^2))
    (hpair : Q-α*(C'-C)≤ -(3*α/8)*M+(R+(A-H')+ε^2)/16+tariff α*(M+I+Z+ε^2)) :
    sharp H' R' α C'-sharp H R α C+(R+(A-H'))/4+F≤ε^2*(1+H) := by
  unfold tariff at *
  unfold sharp
  nlinarith only [hagg,hpair,hpressure,hheat,hR',hR,hI,hZ,sq_nonneg ε,
    mul_le_of_le_one_left hI ha₁,mul_le_of_le_one_left hZ ha₁,
    mul_le_of_le_one_left (sq_nonneg ε) ha₁,mul_nonneg ha hM,mul_nonneg (sq_nonneg ε) hH]

end
end ColdStartV13.V0106PaidPairDrop
#assert_standard_axioms ColdStartV13.V0106PaidPairDrop.receipt
#assert_standard_axioms ColdStartV13.V0106PaidPairDrop.actual
