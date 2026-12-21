import ColdStartV13.V0106PaidPairDrop

/-! Exact arithmetic join of the signed original gain/time and projection
conclusions. There is just one maximum and the same signed endpoint
difference D on both sides; no division by its size or by T occurs. -/
namespace ColdStartV13.V0106SharedReceipt
open V0106PaidPairDrop
noncomputable section

theorem actual {α M D Q P P' R G ε T Lprice qprice η decay : ℝ}
    (ha : 0 ≤ α) (hRG : 0 ≤ R+G+ε^2) (hT : 0 ≤ T)
    (hP : D-M/8-Lprice*(R+G+ε^2)-qprice*decay*T ≤ P'-P)
    (hB : α*M/2-6*α*η*T ≤ α*D-Q)
    (hL : α*Lprice ≤ 1/16)
    (hq : qprice*decay+6*η ≤ 1/16777216) :
    Q-α*(P'-P) ≤ -(3*α/8)*M+(R+G+ε^2)/16+tariff α*T := by
  apply V0106PaidPairDrop.receipt ha (D:=D)
    (eP := Lprice*(R+G+ε^2)+qprice*decay*T) (eB := 6*α*η*T)
  · linarith only [hP]
  · exact hB
  · unfold tariff
    calc
      _ = (α*Lprice)*(R+G+ε^2) + (qprice*decay+6*η)*(α*T) := by ring
      _ ≤ (1/16)*(R+G+ε^2) + (1/16777216)*(α*T) :=
        add_le_add (mul_le_mul_of_nonneg_right hL hRG)
          (mul_le_mul_of_nonneg_right hq (mul_nonneg ha hT))
      _ = _ := by ring
end
end ColdStartV13.V0106SharedReceipt

#assert_standard_axioms ColdStartV13.V0106SharedReceipt.actual
#print axioms ColdStartV13.V0106SharedReceipt.actual
