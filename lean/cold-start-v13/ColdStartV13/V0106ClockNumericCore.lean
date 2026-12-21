import ColdStartV13.ClockScheduledHstarPrice

/-! Fixed manuscript pressure polynomial, sharing the existing detached clock coefficients. -/
namespace ColdStartV13.VisitMeanForcePressurePolynomial
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section

def qPolynomial (b : ℝ) : ℝ≥0∞ :=
  2*4*ENNReal.ofReal (3*(120*b^3)) +
    2*ENNReal.ofReal ((2:ℝ)^86*b^24)*Data.pricePolynomial b +
    8*ENNReal.ofReal (16*Real.exp 1*b^2)

end
end ColdStartV13.VisitMeanForcePressurePolynomial

