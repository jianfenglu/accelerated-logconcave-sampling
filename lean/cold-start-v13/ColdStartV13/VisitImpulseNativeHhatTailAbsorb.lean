import ColdStartV13.VisitImpulseConcreteClockCore
import ColdStartV13.VisitImpulseNativeHhatTailSize

namespace ColdStartV13.VisitImpulseNativeHhatTailAbsorb
open MeasureTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseNativeHhatFixedLengthCap ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitLengthEnds
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def coeff (_C : Data d) : ℝ≥0∞ := ENNReal.ofReal (hi*5529600*Real.exp 1)
theorem slack (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4)*(1+Data.excess Λ ν) ≤
      ENNReal.ofReal C.a*
        (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
          ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
  let ε := Precision.ε₀ C.A C.k
  let ξ := Precision.ξ C.A C.k C.κ
  let K := Data.excess Λ ν
  have hA : 90≤C.A := by have := C.hA; omega
  have hκ : 0≤C.κ := (show (0:ℝ)≤1 by norm_num).trans C.hk
  have hξ : 0≤ξ := by unfold ξ Precision.ξ; positivity
  have hε : 0≤ε := (Precision.ε₀_pos (by have := C.k16;omega)).le
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hReal := VisitImpulseClockCross.scheduled_slack (I:=0) (M:=0) (B:=K.toReal)
    hA C.cut (s:=C.s) rfl C.pars.2.2 hκ le_rfl ENNReal.toReal_nonneg le_rfl
    (VisitImpulseLocalAvTailSize.steps_growth C)
  have hh := ENNReal.ofReal_le_ofReal hReal
  simp only [zero_add,add_zero] at hh
  change ENNReal.ofReal (ε^4*(1+K.toReal)) ≤
    ENNReal.ofReal (C.a*(ξ*K.toReal+ε^2)) at hh
  rw [ENNReal.ofReal_mul (pow_nonneg hε _),ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal hK,ENNReal.ofReal_mul C.pars.1.le,
      ENNReal.ofReal_add (mul_nonneg hξ ENNReal.toReal_nonneg) (pow_nonneg hε _),
      ENNReal.ofReal_mul hξ,ENNReal.ofReal_toReal hK] at hh
  have hpow : ENNReal.ofReal (ε^2)=ENNReal.ofReal ε ^ 2 := ENNReal.ofReal_pow hε 2
  rw [hpow] at hh
  exact hh

/-- Absorb the exact original length edge density, now for the Φ⁰
lag–velocity cost, into the unchanged phase and epsilon-squared bill. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*cap C Λ ν) ≤
      coeff C*ENNReal.ofReal C.a*
        (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
          ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
  exact (VisitImpulseNativeHhatTailSize.weighted C Λ ν).trans
    ((mul_le_mul' le_rfl (slack C Λ ν)).trans_eq (mul_assoc _ _ _).symm)

end
end ColdStartV13.VisitImpulseNativeHhatTailAbsorb
#print axioms ColdStartV13.VisitImpulseNativeHhatTailAbsorb.actual
