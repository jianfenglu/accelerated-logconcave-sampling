import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace ColdStartV13.VisitImpulseLocalIntegratedAgainst
open Set MeasureTheory InnerProductSpace
noncomputable section
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

def value (F:A×ℝ→E) (S:A→E) (q:A):ℝ :=
  inner ℝ (S q) (∫t in (0:ℝ)..1,F (q,t))

theorem interval_meas (F:A×ℝ→E) (hF:Measurable F) :
    Measurable (fun q:A=>∫t in (0:ℝ)..1,F (q,t)) :=by
  let R:=volume.restrict (Ioc (0:ℝ) 1)
  have hI:Measurable (fun q:A=>∫t,F (q,t) ∂R):=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  simpa only [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)] using hI

theorem meas (F:A×ℝ→E) (hF:Measurable F) (S:A→E) (hS:Measurable S):
    Measurable (value F S) :=
  continuous_inner.measurable.comp (hS.prodMk (interval_meas F hF))

end
end ColdStartV13.VisitImpulseLocalIntegratedAgainst
#print axioms ColdStartV13.VisitImpulseLocalIntegratedAgainst.interval_meas
#print axioms ColdStartV13.VisitImpulseLocalIntegratedAgainst.meas
