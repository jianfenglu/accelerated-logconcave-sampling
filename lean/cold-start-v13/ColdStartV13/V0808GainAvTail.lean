import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitImpulseLocalAvTail
import ColdStartV13.V0808GainTailNumerics

/-! One direct-gain square may cost a times T (the W velocity) or T
(the tj-weighted retained K slot). The original sampled-length edge
transfer uses the exact same conditional F at each length. -/
namespace ColdStartV13.V0808GainAvTail
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitLengthEnds ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def bill (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) : ℝ≥0∞ :=
  C.maximum step Λ+Ipos+
    ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

theorem tail (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*
      (ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν)))≤
        V0808GainTailNumerics.coeff C*ENNReal.ofReal C.a*
          (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
            ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
  let a := ENNReal.ofReal (hi*5529600*Real.exp 1)
  let u := (2:ℝ)^(-30*(C.L:ℝ))
  let q := C.q⁻¹^660
  let K := Data.excess Λ ν
  have hH : 0≤hi := by norm_num [hi]
  have hm : 0≤(5529600:ℝ)*Real.exp 1 := by positivity
  have hU : 0≤u := by unfold u; positivity
  have ha : a=ENNReal.ofReal hi*ENNReal.ofReal (5529600*Real.exp 1) := by
    dsimp only [a]
    rw [show hi*5529600*Real.exp 1=hi*(5529600*Real.exp 1) by ring,ENNReal.ofReal_mul hH]
  have hT : ENNReal.ofReal (tailConstant C.L)=
      ENNReal.ofReal (5529600*Real.exp 1)*ENNReal.ofReal u := by
    unfold tailConstant
    rw [ENNReal.ofReal_mul hm]
  calc
    _ = a*(ENNReal.ofReal (u*q)*(1+K)) := by
      rw [ha,hT,ENNReal.ofReal_mul hU]
      ring
    _ ≤ a*(ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4)*(1+K)) :=
      mul_le_mul' le_rfl (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (V0808GainTailNumerics.dyadic C)) le_rfl)
    _ ≤ _ := (mul_le_mul' le_rfl (V0808GainTailNumerics.slack C Λ ν)).trans_eq
      (mul_assoc _ _ _).symm

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) (P b : ℝ≥0∞) (hb : ENNReal.ofReal C.a≤b)
    (F : ℝ→ℝ≥0∞) (hF : Measurable F)
    (hΩ : (∫⁻s,F s ∂survivalMeasure d step)≤P*b*bill C step Λ ν Ipos)
    (hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      F s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν)) :
    (∫⁻s,F s ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
        b*bill C step Λ ν Ipos := by
  let T := bill C step Λ ν Ipos
  let R := ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
  let D := ENNReal.ofReal (cutoffConstant C.L)
  let B := V0808GainTailNumerics.coeff C
  have hT : R≤T := by
    unfold R T bill
    rw [add_assoc (C.maximum step Λ+Ipos)]
    exact self_le_add_left _ _
  have hLen := VisitImpulseLocalAvTail.actual d step (Nat.cast_nonneg C.L) F hF _ hTail
  calc
    _≤D*(∫⁻s,F s ∂survivalMeasure d step)+
        ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*
          (ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν))) := hLen
    _≤D*(P*b*T)+ B*b*T := add_le_add (mul_le_mul' le_rfl hΩ)
      ((tail C Λ ν).trans (mul_le_mul' (mul_le_mul' le_rfl hb) hT))
    _=_ := by ring

#print axioms tail
#assert_standard_axioms ColdStartV13.V0808GainAvTail.tail
#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainAvTail.actual
end
end ColdStartV13.V0808GainAvTail
