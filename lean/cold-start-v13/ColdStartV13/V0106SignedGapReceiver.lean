import ColdStartV13.V0106SharedReceipt
import Mathlib.Basic.ENNReal.Operations

/-! Preserve both signs of the signed source budget and carry the
extended-valued entropy coordinates through the last arithmetic join. -/
namespace ColdStartV13.V0106SignedGapReceiver
open V0106PaidPairDrop ScoreAlgebra
open scoped ENNReal
noncomputable section

theorem actual {X Y : ℝ≥0∞} (hx : X ≠ ⊤)
    {α M D Q P P' R G' ε H I Z F Lprice qprice η decay : ℝ}
    (ha : 0 ≤ α) (ha1 : α ≤ 1) (hH : 0 ≤ H) (hI : 0 ≤ I) (hZ : 0 ≤ Z)
    (hM : 0 ≤ M) (hR : R = I/131072+Z) (hG' : 0 ≤ G')
    (hheat : G' ≤ X.toReal-Y.toReal)
    (hagg : X.toReal-H ≤ Q + tariff α*(M+I+Z+ε^2))
    (hpressure : F ≤ tariff α*(M+I+Z+ε^2))
    (hP : D-M/8-Lprice*(R+(X.toReal-Y.toReal)+ε^2)-
       qprice*decay*(M+I+Z+ε^2) ≤ P'-P)
    (hB : α*M/2-6*α*η*(M+I+Z+ε^2) ≤ α*D-Q)
    (hL : α*Lprice ≤ 1/16)
    (hq : qprice*decay+6*η ≤ 1/16777216) :
    let b := 4*(ε^2*(1+H)+sharp H R α P-sharp Y.toReal G' α P'-F)-R
    X + ENNReal.ofReal (-b) ≤ Y + ENNReal.ofReal b := by
  intro b
  by_cases hy : Y = ⊤
  · simp [hy]
  have hT : 0 ≤ M+I+Z+ε^2 := by positivity
  have hRG : 0 ≤ R+(X.toReal-Y.toReal)+ε^2 := by
    linarith only [hG',hheat,hR,hI,hZ,sq_nonneg ε]
  have hpair := V0106SharedReceipt.actual ha hRG hT hP hB hL hq
  have h := V0106PaidPairDrop.actual ha ha1 hH hI hZ hM hR hG' hheat hagg hpressure hpair
  have hr : X.toReal ≤ Y.toReal + b := by
    dsimp only [b]
    linarith only [h]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨hx,ENNReal.ofReal_ne_top⟩)
    (ENNReal.add_ne_top.mpr ⟨hy,ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hx ENNReal.ofReal_ne_top,ENNReal.toReal_add hy ENNReal.ofReal_ne_top]
  by_cases hn : 0 ≤ b
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hn),ENNReal.toReal_zero,add_zero,
      ENNReal.toReal_ofReal hn]
    exact hr
  · have hb : b ≤ 0 := le_of_not_ge hn
    rw [ENNReal.ofReal_eq_zero.mpr hb,ENNReal.toReal_zero,add_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hb)]
    linarith only [hr]
end
end ColdStartV13.V0106SignedGapReceiver
#assert_standard_axioms ColdStartV13.V0106SignedGapReceiver.actual
#print axioms ColdStartV13.V0106SignedGapReceiver.actual
