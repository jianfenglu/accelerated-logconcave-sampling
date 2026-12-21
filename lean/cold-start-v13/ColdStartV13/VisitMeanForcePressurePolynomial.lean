import ColdStartV13.VisitMeanForcePaidGainEnvelope
import ColdStartV13.VisitCoefficientPhysicalDyadic
import ColdStartV13.V0106ClockNumericCore

/-! Combine the exact native Ω and fresh-center clocks as a single
q-polynomial pressure tariff under the original dyadic schedule. -/
namespace ColdStartV13.VisitMeanForcePressurePolynomial
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitMeanForceSurvivalBudget
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def staticPrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (16*Real.exp 1*C.q⁻¹^2*C.a*((base C)⁻¹)^2)

def omegaPrice (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) (ξ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal hi*(ENNReal.ofReal (4*ξ^2)*
    (ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν)+
    ENNReal.ofReal ((2:ℝ)^86*(C.q⁻¹)^24*C.a)*
      (Data.pricePolynomial C.q⁻¹*pressureT C step Λ ν Ipos))

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) (ξ : ℝ) :
    2*omegaPrice C step Λ ν Ipos ξ+8*staticPrice C ≤
      qPolynomial C.q⁻¹*
        (ENNReal.ofReal (ξ^2)*Data.excess Λ ν+ENNReal.ofReal C.a*pressureT C step Λ ν Ipos) := by
  let T := pressureT C step Λ ν Ipos
  let K := Data.excess Λ ν
  let b := C.q⁻¹
  let X₀ := ENNReal.ofReal (ξ^2)*K
  let Y₀ := ENNReal.ofReal C.a*T
  let c := ENNReal.ofReal (3*(120*b^3))
  let f := ENNReal.ofReal ((2:ℝ)^86*b^24)
  let p := Data.pricePolynomial b
  let g := ENNReal.ofReal (16*Real.exp 1*b^2)
  have hε : (base C)⁻¹=Precision.ε₀ C.A C.k := (Precision.ε₀_dyadic C.k16 rfl).symm
  have hε₀ : 0≤Precision.ε₀ C.A C.k := by
    rw [←hε]
    exact inv_nonneg.mpr (pow_nonneg (by norm_num : (0:ℝ)≤2) _)
  have hT : ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≤T :=
    self_le_add_left _ _
  have hS : staticPrice C≤g*Y₀ := by
    unfold staticPrice
    have hEq : ENNReal.ofReal (16*Real.exp 1*b^2*C.a*((base C)⁻¹)^2)=
        g*(ENNReal.ofReal C.a*ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
      rw [hε,ENNReal.ofReal_mul (show 0≤16*Real.exp 1*b^2*C.a from
        mul_nonneg (by positivity) C.pars.1.le), ENNReal.ofReal_mul' C.pars.1.le,
        ENNReal.ofReal_pow hε₀ 2]
      simp only [g,mul_assoc]
    change ENNReal.ofReal (16*Real.exp 1*b^2*C.a*((base C)⁻¹)^2)≤_
    rw [hEq]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hT)
  have hO : omegaPrice C step Λ ν Ipos ξ ≤ 4*c*X₀+f*p*Y₀ := by
    have hh : ENNReal.ofReal hi≤1 :=
      (ENNReal.ofReal_le_ofReal (show hi≤(1:ℝ) by norm_num [hi])).trans_eq ENNReal.ofReal_one
    have hscore : ENNReal.ofReal (4*ξ^2)*(ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*K)=4*c*X₀ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),show ENNReal.ofReal 4=4 by norm_num]
      change 4*ENNReal.ofReal (ξ^2)*(c*K)=4*c*(ENNReal.ofReal (ξ^2)*K)
      ac_rfl
    have htable : ENNReal.ofReal ((2:ℝ)^86*b^24*C.a)*(p*T)=f*p*Y₀ := by
      rw [ENNReal.ofReal_mul' C.pars.1.le]
      change f*ENNReal.ofReal C.a*(p*T)=f*p*(ENNReal.ofReal C.a*T)
      ac_rfl
    change ENNReal.ofReal hi*(ENNReal.ofReal (4*ξ^2)*
      (ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*K)+
      ENNReal.ofReal ((2:ℝ)^86*b^24*C.a)*(p*T))≤_
    rw [hscore,htable]
    exact (mul_le_mul' hh le_rfl).trans_eq (one_mul _)
  calc
    _ ≤ 2*(4*c*X₀+f*p*Y₀)+8*(g*Y₀) :=
      add_le_add (mul_le_mul' le_rfl hO) (mul_le_mul' le_rfl hS)
    _ = (2*4*c)*X₀+(2*f*p)*Y₀+(8*g)*Y₀ := by rw [mul_add]; simp only [mul_assoc]
    _ ≤ (2*4*c)*(X₀+Y₀)+(2*f*p)*(X₀+Y₀)+(8*g)*(X₀+Y₀) :=
      add_le_add (add_le_add (mul_le_mul' le_rfl (self_le_add_right _ _))
        (mul_le_mul' le_rfl (self_le_add_left _ _))) (mul_le_mul' le_rfl (self_le_add_left _ _))
    _ = _ := by
      change (2*4*c)*(X₀+Y₀)+(2*f*p)*(X₀+Y₀)+(8*g)*(X₀+Y₀)=
        (2*4*c+2*f*p+8*g)*(X₀+Y₀)
      rw [add_mul,add_mul]

#print axioms actual
end
end ColdStartV13.VisitMeanForcePressurePolynomial
