import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainTailNumerics

/-! Absorb the exact positive sampled-length Gram tail. The q⁻⁶⁰
cap belongs only to the tail and never enters the written sharp star. -/
namespace ColdStartV13.V0808InitialHeldGramTail
open MeasureTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitLengthDensity (hi)
open ColdStartV13.VisitLengthEnds (tailConstant)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    let K := Data.excess Λ ν
    ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*(ENNReal.ofReal (C.q⁻¹^60)*K)) ≤
      ENNReal.ofReal (hi*5529600*Real.exp 1)*
        (ENNReal.ofReal C.a*
          (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*K+
            ENNReal.ofReal (Precision.ε₀ C.A C.k)^2)) := by
  intro K
  let A := ENNReal.ofReal (hi*5529600*Real.exp 1)
  let B := (2:ℝ)^(-30*(C.L:ℝ))
  have hB : 0≤B := by unfold B; positivity
  have hM : 0≤(5529600:ℝ)*Real.exp 1 := by positivity
  have hHi : 0≤hi := by norm_num [hi]
  have hq : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
  have hDy : B*C.q⁻¹^60≤(Precision.ε₀ C.A C.k)^4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide : 60≤660)) hB).trans
      (V0808GainTailNumerics.dyadic C)
  have hA : A=ENNReal.ofReal hi*ENNReal.ofReal (5529600*Real.exp 1) := by
    unfold A
    rw [show hi*5529600*Real.exp 1=hi*(5529600*Real.exp 1) by ring,ENNReal.ofReal_mul hHi]
  have hT : ENNReal.ofReal (tailConstant C.L)=ENNReal.ofReal (5529600*Real.exp 1)*ENNReal.ofReal B := by
    unfold tailConstant B
    rw [ENNReal.ofReal_mul hM]
  calc
    _ = A*(ENNReal.ofReal (B*C.q⁻¹^60)*K) := by
      rw [hA,hT,ENNReal.ofReal_mul hB]
      ring
    _ ≤ A*(ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4)*(1+K)) :=
      mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hDy) (self_le_add_left _ _))
    _ ≤ _ := mul_le_mul' le_rfl (V0808GainTailNumerics.slack C Λ ν)

end
end ColdStartV13.V0808InitialHeldGramTail
#assert_standard_axioms ColdStartV13.V0808InitialHeldGramTail.actual
#print axioms ColdStartV13.V0808InitialHeldGramTail.actual
