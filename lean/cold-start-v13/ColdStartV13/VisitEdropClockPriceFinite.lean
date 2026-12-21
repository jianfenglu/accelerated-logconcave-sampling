import ColdStartV13.VisitCoefficientInitialPricePolynomial
import ColdStartV13.VisitCoefficientLocalPolynomial
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitLengthDensity
import ColdStartV13.VisitLengthEnds
import ColdStartV13.VisitImpulseNativeHhatManuscriptPrice
import ColdStartV13.VisitImpulseNativeHhatTailAbsorb
import ColdStartV13.StandardAxiomAudit
import Mathlib.Tactic.Finiteness

/-! The manuscript's exact five numerical definitions, without importing the
signed entropy estimate. Finiteness does not require bounding any physical
integral: each scalar is built only from real coefficients and finite sums
and products in ENNReal. -/
open scoped ENNReal
noncomputable section
variable {d : ℕ}

namespace ColdStartV13.VisitImpulseLocalClockActualSelected
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.VisitCoefficientPrecisionCeiling ColdStartV13.VisitCoefficientLocalPolynomial
open ColdStartV13.VisitLengthEnds ColdStartV13.VisitLengthDensity

def onePolynomial (C:Data d):ℝ≥0∞ :=
  let P:=pricePolynomial C.q⁻¹
  (2+ENNReal.ofReal (3*cap C))+
    ENNReal.ofReal (cutoffConstant C.L)*2*(P+1+4*ENNReal.ofReal (poly C)*P)+
    ENNReal.ofReal (hi*5529600*Real.exp 1)

end ColdStartV13.VisitImpulseLocalClockActualSelected

namespace ColdStartV13.VisitImpulseClockEstimates
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)

def rootPrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2:ℝ)*(1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*
    pricePolynomial C.q⁻¹)

def localScorePrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (4*C.q⁻¹^4)*VisitImpulseLocalClockActualSelected.onePolynomial C

def localLagPrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal C.q⁻¹*VisitImpulseNativeHhatManuscriptPrice.price C

def clockPrice (C : Data d) : ℝ≥0∞ :=
  rootPrice C+1+localScorePrice C+localLagPrice C

end ColdStartV13.VisitImpulseClockEstimates

namespace ColdStartV13.VisitEdropClockBillFinite
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseClockEstimates

theorem price_finite (C : Data d) : clockPrice C≠⊤ := by
  unfold clockPrice rootPrice localScorePrice localLagPrice
    VisitImpulseLocalClockActualSelected.onePolynomial
    VisitImpulseNativeHhatManuscriptPrice.price VisitImpulseNativeHhatTailAbsorb.coeff
    Data.pricePolynomial
  finiteness

end ColdStartV13.VisitEdropClockBillFinite
end

#assert_standard_axioms ColdStartV13.VisitImpulseLocalClockActualSelected.onePolynomial
#assert_standard_axioms ColdStartV13.VisitImpulseClockEstimates.rootPrice
#assert_standard_axioms ColdStartV13.VisitImpulseClockEstimates.localScorePrice
#assert_standard_axioms ColdStartV13.VisitImpulseClockEstimates.localLagPrice
#assert_standard_axioms ColdStartV13.VisitImpulseClockEstimates.clockPrice
#assert_standard_axioms ColdStartV13.VisitEdropClockBillFinite.price_finite

#print axioms ColdStartV13.VisitImpulseLocalClockActualSelected.onePolynomial
#print axioms ColdStartV13.VisitImpulseClockEstimates.rootPrice
#print axioms ColdStartV13.VisitImpulseClockEstimates.localScorePrice
#print axioms ColdStartV13.VisitImpulseClockEstimates.localLagPrice
#print axioms ColdStartV13.VisitImpulseClockEstimates.clockPrice
#print axioms ColdStartV13.VisitEdropClockBillFinite.price_finite
