import ColdStartV13.VisitLengthDensity
import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.StandardAxiomAudit

/-! The clock integration and the OU refresh tariff use one and the same
fresh scalar law. This is equality of measures, not equality only of a
moment or an approximation by a uniform length distribution. -/
namespace ColdStartV13.V0903QuantitativeScalarLength
open MeasureTheory ProbabilityTheory
open VisitLengthDensity (law)
open VisitOuterArithmetic (sampleLength)
open VisitGaussianSupply (Realization baseMeasure readScalar)
open KineticLengthHistoryLaw (lengthScalarLaw)
noncomputable section

theorem actual (d t:ℕ):law d t=lengthScalarLaw:=by
  let R:=fun w:Realization d=>(readScalar w t 0,readScalar w t 1)
  let f:=fun z:ℝ×ℝ=>sampleLength (1/16) z.1 z.2
  have mr:Measurable R:=by
    change Measurable (fun w:Realization d=>(w (.inl (t,(0:Fin 2))),w (.inl (t,(1:Fin 2)))))
    exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have mf:Measurable f:=by unfold f sampleLength;fun_prop
  have e:(baseMeasure d).map R=RandomLengthDisintegration.lengthPairLaw:=(VisitLengthSurvival.lengthPair_hasLaw (d:=d) t).map_eq
  change (baseMeasure d).map (f ∘ R)=RandomLengthDisintegration.lengthPairLaw.map f
  rw [←Measure.map_map mf mr,e]
end
end ColdStartV13.V0903QuantitativeScalarLength
#assert_standard_axioms ColdStartV13.V0903QuantitativeScalarLength.actual
