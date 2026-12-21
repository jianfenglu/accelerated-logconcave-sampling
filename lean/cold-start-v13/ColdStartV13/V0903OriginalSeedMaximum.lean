import ColdStartV13.VisitGainTimeTableMaximumFinite
import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.PhysicalLengthReplay
import ColdStartV13.StandardAxiomAudit
/-! The left side selects only the original seed and the physical table;
the comparison probability in the quantitative upper bound is arbitrary.
Taking it equal to the true Gaussian position marginal makes that price zero. -/
namespace ColdStartV13.V0903OriginalSeedMaximum
open MeasureTheory ProbabilityTheory InformationTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open PhysicalLengthReplay (seedLaw)
open scoped ENNReal
noncomputable section
theorem excess_target {d:ℕ}(ν:Measure (Space d))[IsProbabilityMeasure ν] :
    Data.excess (seedLaw d) ν=0 := by
  let γ:=stdGaussian (Space d)
  change ENNReal.ofReal ((klDiv (γ.prod γ) (ν.prod γ)).toReal-(klDiv (γ.prod γ).fst ν).toReal)=0
  rw [VisitImpulseSourceEntropy.prod_same γ ν γ,Measure.fst_prod,sub_self,ENNReal.ofReal_zero]

theorem actual {d:ℕ}(D:Data d)(j:ℕ) : D.maximum j (seedLaw d)=0 := by
  let γ:=stdGaussian (Space d)
  have hs:seedLaw d=γ.prod γ:=rfl
  have h : klDiv (seedLaw d) (γ.prod γ)≠⊤:=by rw [hs,klDiv_self];exact ENNReal.zero_ne_top
  have hz:=excess_target γ
  exact le_antisymm (by simpa only [hz,mul_zero] using VisitGainTimeTableMaximumFinite.maximum D j (seedLaw d) γ h) bot_le
end
end ColdStartV13.V0903OriginalSeedMaximum
#assert_standard_axioms ColdStartV13.V0903OriginalSeedMaximum.actual
#assert_standard_axioms ColdStartV13.V0903OriginalSeedMaximum.excess_target
#print axioms ColdStartV13.V0903OriginalSeedMaximum.actual
