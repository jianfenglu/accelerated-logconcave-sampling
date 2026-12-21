import ColdStartV13.V0903QuantitativeScalarLength
import ColdStartV13.ClockScheduledHstarPrice

/-! A sampled fresh length and its survival measure are independent of the
*label* of the next innovation pair. The incoming phase itself is not
shifted. Thus the table maximum charged at step j is literally the one at
the corresponding (j+1) history label, not merely bounded by another
larger maximum. -/
namespace ColdStartV13.V0903QuantitativeClockIndex
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitLengthDensity (law)
open MeasureTheory ProbabilityTheory
noncomputable section

theorem weight (d j k:ℕ):ClockSurvivalTablePrice.survivalMeasure d j=ClockSurvivalTablePrice.survivalMeasure d k:=by
  simp only [ClockSurvivalTablePrice.survivalMeasure,VisitLengthOmega.timeWeight,V0903QuantitativeScalarLength.actual]

theorem maximum {d:ℕ}(D:Data d)(j k:ℕ)(Λ:Measure (Space d×Space d))[IsProbabilityMeasure Λ]:
    D.maximum j Λ=D.maximum k Λ:=by
  simp only [Data.maximum,Data.localMaximum,weight d j k]
end
end ColdStartV13.V0903QuantitativeClockIndex
#assert_standard_axioms ColdStartV13.V0903QuantitativeClockIndex.weight
#assert_standard_axioms ColdStartV13.V0903QuantitativeClockIndex.maximum
