import ColdStartV13.V0106Growth
import ColdStartV13.V0106Scale
import ColdStartV13.V0106ClockNumericCore
import ColdStartV13.VisitImpulseClockQEnvelopeCoefficients
import Mathlib.Tactic.Finiteness

/-! Exact q-polynomials of both source clocks charged simultaneously, with
a universal threshold independent of dimension and accuracy. -/
namespace ColdStartV13.V0106ClockShrink
open scoped ENNReal
open ColdStartV13.V0106Growth ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseClockQEnvelope ColdStartV13.VisitMeanForcePressurePolynomial
noncomputable section

macro "v0106_growth" : tactic => `(tactic|
  repeat' first | assumption | exact rx | apply rc | (apply ec; finiteness)
                | apply er | apply ra | apply rm | apply rp | apply ea | apply ColdStartV13.V0106Growth.em)

theorem price : EG Data.pricePolynomial := by
  unfold Data.pricePolynomial
  v0106_growth

theorem clock : EG qEnvelope := by
  have hi : RG initAt := by unfold initAt invAt capAt; v0106_growth
  have hl : RG localAt := by unfold localAt capAt invAt; v0106_growth
  have hc : EG cutAt := by unfold cutAt; v0106_growth
  have hcap : RG capAt := by unfold capAt; v0106_growth
  unfold qEnvelope rootAt scoreAt lagAt tailAt
  have hp := price
  v0106_growth

theorem pressure : EG qPolynomial := by
  unfold qPolynomial
  have hp := price
  v0106_growth

/-- Simultaneously shrink the sum of the literal two tariffs.  Already
in extended-real form, so multiplying an entropy budget needs no division. -/
theorem native (E δ : ℝ) (hE : 0≤E) (hδ : 0<δ) (u : ℕ) :
    ∃ N : ℕ, ∀ {d : ℕ} (C : Data d), N≤C.A →
      V0106Scale.alpha C.A C.k*(E*(1+(C.L:ℝ))^u)≤δ ∧
      (qEnvelope C.q⁻¹+2*qPolynomial C.q⁻¹+6000)*ENNReal.ofReal (Real.sqrt C.a)≤
        ENNReal.ofReal (δ*V0106Scale.alpha C.A C.k) := by
  obtain ⟨D,v,hD,h⟩ := ea (ea clock (V0106Growth.em (en 2) pressure)) (en 6000)
  obtain ⟨N,H⟩ := V0106Scale.shrink E D δ hE hD hδ u v
  refine ⟨N,?_⟩
  intro d C hN
  have hb := (H hN C.k16 (s:=C.s) rfl C.cut)
  have hq0 : 0<C.q := C.frame.q_pos
  have hqc : C.q^2≤(1/2:ℝ) := C.frame.q_ceil
  have hq1 : C.q≤1 := by nlinarith only [hqc,sq_nonneg (C.q-1)]
  have hq : 1≤C.q⁻¹ := (one_le_inv₀ hq0).2 hq1
  refine ⟨hb.1,?_⟩
  calc
    _ ≤ ENNReal.ofReal (D*(C.q⁻¹)^v)*ENNReal.ofReal (Real.sqrt C.a) :=
      mul_le_mul' (h _ hq) le_rfl
    _ = ENNReal.ofReal ((D*(C.q⁻¹)^v)*Real.sqrt C.a) :=
      (ENNReal.ofReal_mul (mul_nonneg hD (pow_nonneg (by linarith : 0≤C.q⁻¹) _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb.2

end
end ColdStartV13.V0106ClockShrink
#assert_standard_axioms ColdStartV13.V0106ClockShrink.native
