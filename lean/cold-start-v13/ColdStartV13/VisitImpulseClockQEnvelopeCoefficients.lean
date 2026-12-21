import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitSkewMarkPolynomial
import ColdStartV13.StandardAxiomAudit
import Mathlib.Tactic.Finiteness

/-! The manuscript's original pure q-only envelope, factored from the
native clock domination theorem. The coefficient definitions and fully
qualified names remain identical to those of the original formulation. -/
namespace ColdStartV13.VisitImpulseClockQEnvelope
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledHstarPrice.Data
open scoped ENNReal
noncomputable section

/-- The polynomial coefficients below contain only absolute constants;
the sole variable is b=q⁻¹ (and b is nonnegative). -/
def capAt (b : ℝ) : ℝ := 120*b^3
def invAt (b : ℝ) : ℝ := (2:ℝ)^30*b^9
def initAt (b : ℝ) : ℝ :=
  3*(6*(2+1792*b^5)^2+16*(12*invAt b)^2*capAt b)
def localAt (b : ℝ) : ℝ :=
  3*((10000*b^8)^2+5*(4*(12*invAt b)^2*capAt b+
    4*(300*VisitSkewMarkPolynomial.skewC^7*b^63)^2*capAt b))
def cutAt (b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (14400*(64*b^3)^4)
def tailAt : ℝ≥0∞ := ENNReal.ofReal ((1/16:ℝ)*5529600*Real.exp 1)

def rootAt (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2:ℝ)*(1+ENNReal.ofReal (initAt b)*pricePolynomial b)
def scoreAt (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4*b^4)*((2+ENNReal.ofReal (3*capAt b))+
    cutAt b*2*(pricePolynomial b+1+4*ENNReal.ofReal (localAt b)*pricePolynomial b)+tailAt)
def lagAt (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal b*(cutAt b*(1+4*ENNReal.ofReal (localAt b)*pricePolynomial b)+tailAt)
def qEnvelope (b : ℝ) : ℝ≥0∞ := rootAt b+1+scoreAt b+lagAt b

theorem one_le (b : ℝ) : (1 : ℝ≥0∞) ≤ qEnvelope b := by
  unfold qEnvelope
  calc
    1 ≤ rootAt b+1 := by simpa only [zero_add] using add_le_add (show (0:ℝ≥0∞)≤rootAt b from bot_le) (le_refl (1:ℝ≥0∞))
    _ ≤ rootAt b+1+scoreAt b := le_add_right le_rfl
    _ ≤ _ := le_add_right le_rfl

theorem q_finite (b : ℝ) : qEnvelope b≠⊤ := by
  unfold qEnvelope rootAt scoreAt lagAt cutAt tailAt Data.pricePolynomial
  finiteness

end
end ColdStartV13.VisitImpulseClockQEnvelope

#assert_standard_axioms ColdStartV13.VisitImpulseClockQEnvelope.one_le
#assert_standard_axioms ColdStartV13.VisitImpulseClockQEnvelope.q_finite
