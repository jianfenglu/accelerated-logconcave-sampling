import ColdStartV13.VisitImpulseLocalAvTailAbsorb
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! The coarse old-root Gram cap is used only for the exact native
sampled-length tail. Its q power is far below the already verified
dyadic margin, so the tail is paid by the original phase budget. -/
namespace ColdStartV13.VisitGainTimeInitialGramTail
open MeasureTheory Set
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitLengthDensity (hi)
open ColdStartV13.VisitLengthEnds (tailConstant)
open ColdStartV13.VisitImpulseLocalAvPolynomial (two_le)
noncomputable section
variable {d : ℕ}

def coefficient (C : Data d) := (21*C.q⁻¹^2*C.a)*(3*VisitCoefficientPrecisionCeiling.cap C)

theorem size (C : Data d) : coefficient C≤C.q⁻¹^660 := by
  let Q := C.q⁻¹
  have hQ : 2≤Q := two_le C
  have hQ₁ : 1≤Q := (by norm_num : (1:ℝ)≤2).trans hQ
  have hp : 7560≤Q^13 := by
    exact (by norm_num : (7560:ℝ)≤2^13).trans
      (pow_le_pow_left₀ (by norm_num) hQ _)
  unfold coefficient VisitCoefficientPrecisionCeiling.cap
  change (21*Q^2*C.a)*(3*(120*Q^3))≤Q^660
  calc
    _ = C.a*(7560*Q^5) := by ring
    _ ≤ 7560*Q^5 := mul_le_of_le_one_left (by positivity) C.pars.2.1
    _ ≤ Q^13*Q^5 := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = Q^18 := by ring
    _ ≤ _ := pow_le_pow_right₀ hQ₁ (by norm_num)

theorem actual (C : Data d) (K : ℝ≥0∞) (hK : K≠⊤) :
    ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*(ENNReal.ofReal (coefficient C)*K))≤
      ENNReal.ofReal (hi*5529600*Real.exp 1)*ENNReal.ofReal C.a*
        (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*K+ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
  let ε := Precision.ε₀ C.A C.k
  let ξ := Precision.ξ C.A C.k C.κ
  let A := ENNReal.ofReal (hi*5529600*Real.exp 1)
  have hA : 90≤C.A := by have := C.hA; omega
  have hε : 0≤ε := (Precision.ε₀_pos (by have := C.k16; omega)).le
  have hξ : 0≤ξ := by unfold ξ Precision.ξ; positivity
  have hκ : 0≤C.κ := (show (0:ℝ)≤1 by norm_num).trans C.hk
  have hR := VisitImpulseClockCross.scheduled_slack (I:=0) (M:=0) (B:=K.toReal)
    hA C.cut (s:=C.s) rfl C.pars.2.2 hκ le_rfl ENNReal.toReal_nonneg le_rfl
    (VisitImpulseLocalAvTailSize.steps_growth C)
  have hSl : ENNReal.ofReal (ε^4)*(1+K)≤
      ENNReal.ofReal C.a*(ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2) := by
    have hh := ENNReal.ofReal_le_ofReal hR
    simp only [zero_add,add_zero] at hh
    change ENNReal.ofReal (ε^4*(1+K.toReal))≤ENNReal.ofReal (C.a*(ξ*K.toReal+ε^2)) at hh
    rw [ENNReal.ofReal_mul (pow_nonneg hε _),ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal hK,ENNReal.ofReal_mul C.pars.1.le,
      ENNReal.ofReal_add (mul_nonneg hξ ENNReal.toReal_nonneg) (pow_nonneg hε _),
      ENNReal.ofReal_mul hξ,ENNReal.ofReal_toReal hK,ENNReal.ofReal_pow hε 2] at hh
    exact hh
  have hT : 0≤(2:ℝ)^(-30*(C.L:ℝ)) := by positivity
  have hM : 0≤(5529600:ℝ)*Real.exp 1 := by positivity
  have hH : 0≤hi := by norm_num [hi]
  have eA : A=ENNReal.ofReal hi*ENNReal.ofReal (5529600*Real.exp 1) := by
    unfold A
    rw [show hi*5529600*Real.exp 1=hi*(5529600*Real.exp 1) by ring,ENNReal.ofReal_mul hH]
  have eT : ENNReal.ofReal (tailConstant C.L)=
      ENNReal.ofReal (5529600*Real.exp 1)*ENNReal.ofReal ((2:ℝ)^(-30*(C.L:ℝ))) := by
    unfold tailConstant
    rw [ENNReal.ofReal_mul hM]
  calc
    _ ≤ ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*(ENNReal.ofReal (C.q⁻¹^660)*K)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (size C)) le_rfl))
    _ = A*(ENNReal.ofReal ((2:ℝ)^(-30*(C.L:ℝ))*C.q⁻¹^660)*K) := by
      rw [eA,eT,ENNReal.ofReal_mul hT]
      ring
    _ ≤ A*(ENNReal.ofReal (ε^4)*(1+K)) := mul_le_mul' le_rfl (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (VisitImpulseLocalAvTailAbsorb.dyadic C)) (self_le_add_left _ _))
    _ ≤ A*(ENNReal.ofReal C.a*(ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2)) := mul_le_mul' le_rfl hSl
    _ = _ := by rw [mul_assoc]

#print axioms size
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialGramTail

