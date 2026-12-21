import ColdStartV13.HeatEndpoint

/-!
# Exact Gaussian heat semigroup, no moment assumptions

The actual joint-law construction agrees with measure convolution by the
scaled standard Gaussian. Characteristic functions multiply and the heat
variances add; no moment, density or regularity premise enters the result.
-/

namespace ColdStartV13.HeatLawSemigroup

open MeasureTheory ProbabilityTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open scoped MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heatLaw_eq_conv (p : Measure E) [IsProbabilityMeasure p] (v : ℝ) :
    heatLaw p v = p ∗ (stdGaussian E).map ((Real.sqrt v) • ·) := by
  rw [heatLaw,Measure.conv,← Measure.map_id (μ:=p),
    Measure.map_prod_map _ _ measurable_id (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Measure.map_id]
  rfl

theorem charFun_heatLaw (p : Measure E) [IsProbabilityMeasure p] {v : ℝ} (hv : 0 ≤ v) (x : E) :
    charFun (heatLaw p v) x = charFun p x * Complex.exp (-((v*‖x‖^2 : ℝ):ℂ)/2) := by
  rw [heatLaw_eq_conv,charFun_conv,charFun_map_smul,charFun_stdGaussian,
    norm_smul,Real.norm_eq_abs,← Complex.ofReal_pow,mul_pow,sq_abs,Real.sq_sqrt hv]

/-- The actual law at variance s+t is the two independent Gaussian steps
of variances s and t, even for probability laws without a first moment. -/
theorem heatLaw_add (p : Measure E) [IsProbabilityMeasure p] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : heatLaw (heatLaw p s) t = heatLaw p (s+t) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsProbabilityMeasure (heatLaw p s) :=
    isProbabilityMeasure_heatLaw p s
  let : IsProbabilityMeasure (heatLaw p (s+t)) :=
    isProbabilityMeasure_heatLaw p (s+t)
  let : IsProbabilityMeasure (heatLaw (heatLaw p s) t) :=
    isProbabilityMeasure_heatLaw (heatLaw p s) t
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_heatLaw _ ht,charFun_heatLaw _ hs,charFun_heatLaw _ (add_nonneg hs ht),
    mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

end
end ColdStartV13.HeatLawSemigroup
