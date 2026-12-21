import ColdStartV13.VisitLengthDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace ColdStartV13.VisitImpulseNativeAvLengthSupport
open Set MeasureTheory ProbabilityTheory
noncomputable section

open ColdStartV13.VisitLengthDensity ColdStartV13.VisitGaussianSupply
  ColdStartV13.VisitGaussianDirection ColdStartV13.VisitOuterArithmetic in
theorem length_positive (d step : ℕ) :
    ∀ᵐ s ∂VisitLengthDensity.law d step,s∈Ioc (0:ℝ) (1/16) := by
  change ∀ᵐ s ∂(baseMeasure d).map (sample step),s∈Ioc (0:ℝ) (1/16)
  apply (ae_map_iff (p:=fun s : ℝ=>s∈Ioc (0:ℝ) (1/16))
    (sample_measurable step).aemeasurable measurableSet_Ioc).mpr
  apply ae_of_all
  intro w
  change (0:ℝ)<sampleLength (1/16) (readScalar w step 0) (readScalar w step 1) ∧
    sampleLength (1/16) (readScalar w step 0) (readScalar w step 1)≤1/16
  exact ⟨by unfold sampleLength; positivity,(sampleLength_small _ _).2⟩

end
end ColdStartV13.VisitImpulseNativeAvLengthSupport
#print axioms ColdStartV13.VisitImpulseNativeAvLengthSupport.length_positive
