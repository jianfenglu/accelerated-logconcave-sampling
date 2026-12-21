import ColdStartV13.VisitImpulseLocalScheduleArithmetic
import ColdStartV13.VisitImpulseLocalAvTailSize

/-! The original dyadic schedule absorbs the explicit local sampled-length
tail into a times the phase-entropy and epsilon-squared budget, with no
additional smallness hypothesis. -/
namespace ColdStartV13.VisitImpulseLocalAvTailAbsorb
open Set MeasureTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitLengthEnds ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitImpulseLocalClockFixedLengthCap
open scoped ENNReal
noncomputable section
variable {d:ℕ}


theorem actual (C:Data d) (Λ:Measure (V (Fin d)×V (Fin d))) (ν:Measure (V (Fin d))):
    ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*bound C Λ ν)≤
      ENNReal.ofReal (hi*5529600*Real.exp 1)*ENNReal.ofReal C.a*
        (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν+
          ENNReal.ofReal (Precision.ε₀ C.A C.k)^2):=by
  let ε:=Precision.ε₀ C.A C.k
  let ξ:=Precision.ξ C.A C.k C.κ
  let K:=ClockScheduledHstarPrice.Data.excess Λ ν
  let A:=ENNReal.ofReal (hi*5529600*Real.exp 1)
  have hA:90≤C.A:=by have := C.hA;omega
  have hκ:0≤C.κ:=(show (0:ℝ)≤1 by norm_num).trans C.hk
  have hξ:0≤ξ:=by unfold ξ Precision.ξ; positivity
  have hε:0≤ε:=(Precision.ε₀_pos (by have := C.k16;omega)).le
  have hK:K≠⊤:=ENNReal.ofReal_ne_top
  have hReal:=VisitImpulseClockCross.scheduled_slack (I:=0) (M:=0) (B:=K.toReal)
    hA C.cut (s:=C.s) rfl C.pars.2.2 hκ le_rfl ENNReal.toReal_nonneg le_rfl
    (VisitImpulseLocalAvTailSize.steps_growth C)
  have hSl : ENNReal.ofReal (ε^4)*(1+K)≤ENNReal.ofReal C.a*
      (ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2):=by
    have hh:=ENNReal.ofReal_le_ofReal hReal
    simp only [zero_add,add_zero] at hh
    change ENNReal.ofReal (ε^4*(1+K.toReal))≤ENNReal.ofReal (C.a*(ξ*K.toReal+ε^2)) at hh
    rw [ENNReal.ofReal_mul (pow_nonneg hε _),ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal hK,ENNReal.ofReal_mul C.pars.1.le,
      ENNReal.ofReal_add (mul_nonneg hξ ENNReal.toReal_nonneg) (pow_nonneg hε _),
      ENNReal.ofReal_mul hξ,ENNReal.ofReal_toReal hK,ENNReal.ofReal_pow hε 2] at hh
    exact hh
  have hE:0≤(2:ℝ)^(-30*(C.L:ℝ)):=by positivity
  have hM:0≤(5529600:ℝ)*Real.exp 1:=by positivity
  have hH:0≤hi:=by norm_num [hi]
  calc
    _≤ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*
        (ENNReal.ofReal (C.q⁻¹^660)*(1+K))):=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (VisitImpulseLocalAvTailSize.coarse C Λ ν))
    _=A*(ENNReal.ofReal ((2:ℝ)^(-30*(C.L:ℝ))*C.q⁻¹^660)*(1+K)):=by
      have eA : A=ENNReal.ofReal hi*ENNReal.ofReal (5529600*Real.exp 1):=by
        unfold A
        rw [show hi*5529600*Real.exp 1=hi*(5529600*Real.exp 1) by ring,ENNReal.ofReal_mul hH]
      have eD : ENNReal.ofReal (tailConstant C.L)=
          ENNReal.ofReal (5529600*Real.exp 1)*ENNReal.ofReal ((2:ℝ)^(-30*(C.L:ℝ))):=by
        unfold tailConstant
        rw [ENNReal.ofReal_mul hM]
      rw [eA,eD,ENNReal.ofReal_mul hE]
      ring
    _≤A*(ENNReal.ofReal (ε^4)*(1+K)):=
      mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (dyadic C)) le_rfl)
    _≤A*(ENNReal.ofReal C.a*(ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2)):=mul_le_mul' le_rfl hSl
    _=_:=by rw [mul_assoc]

end
end ColdStartV13.VisitImpulseLocalAvTailAbsorb
#print axioms ColdStartV13.VisitImpulseLocalAvTailAbsorb.dyadic
#print axioms ColdStartV13.VisitImpulseLocalAvTailAbsorb.actual
