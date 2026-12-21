import ColdStartV13.VisitNativeLogJacobianTraceBound
import ColdStartV13.VisitChartContinuity
import ColdStartV13.VisitTameChartDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
namespace ColdStartV13.VisitPostChartFourthTransport
open MeasureTheory ProbabilityTheory Set Module
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitNativeLogJacobianTraceBound ColdStartV13.VisitFullArrayChart
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => X×E

def absScore (f : S→ℝ) := fderiv ℝ (Real.log ∘ f)
def price (n L H : ℝ) (Q : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (16*L^4)*(Q+ENNReal.ofReal ((n*L*H)^4))

theorem fourth_add (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : (a+b)^4≤16*(a^4+b^4) := by
  rcases le_total a b with h|h
  · calc
      _ ≤ (2*b)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow];nlinarith only [show 0≤a^4 by positivity]
  · calc
      _ ≤ (2*a)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow];nlinarith only [show 0≤b^4 by positivity]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
def fourth (μ : Measure S) (f : S→ℝ) := ∫⁻x,ENNReal.ofReal (‖absScore f x‖^4) ∂μ


end
end ColdStartV13.VisitPostChartFourthTransport
