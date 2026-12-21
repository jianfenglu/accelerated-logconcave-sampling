import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.NormNum
import ColdStartV13.StandardAxiomAudit
open scoped ENNReal
namespace ColdStartV13.V0808TimeTerminalCompact
noncomputable section

theorem enn_bill {P T : ℝ} (hP : 0≤P) (hT : 0≤T)
    (I K : ℝ≥0∞) (hI : I≠⊤) (hK : K≠⊤) :
    ENNReal.ofReal (2*I.toReal+(2*(P*(1+K.toReal))+T*K.toReal))
      = 2*I+(2*(ENNReal.ofReal P*(1+K))+ENNReal.ofReal T*K) := by
  have hi := I.toReal_nonneg
  have hk := K.toReal_nonneg
  have h2 : (0:ℝ)≤2 := by norm_num
  have hG := mul_nonneg hP (add_nonneg zero_le_one hk)
  have hW := mul_nonneg hT hk
  rw [ENNReal.ofReal_add (mul_nonneg h2 hi) (add_nonneg (mul_nonneg h2 hG) hW),
      ENNReal.ofReal_add (mul_nonneg h2 hG) hW, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h2,
      ENNReal.ofReal_mul hP,ENNReal.ofReal_mul hT,ENNReal.ofReal_add zero_le_one hk]
  simp only [ENNReal.ofReal_toReal hI,ENNReal.ofReal_toReal hK,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end
end ColdStartV13.V0808TimeTerminalCompact
#assert_standard_axioms ColdStartV13.V0808TimeTerminalCompact.enn_bill
