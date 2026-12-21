import ColdStartV13.VisitImpulseNativeRootAvLog

/-! The reference probability is shared by the original entrance and
positive-history proofs; it does not import the positive-history recurrence. -/
namespace ColdStartV13.V0106NativeSourceEntropy
open MeasureTheory ProbabilityTheory
open VisitArrayConditioning ClockScheduledHstarPrice VisitImpulseNativeRootAvLog GibbsCurvature
noncomputable section
variable {d : ℕ}

theorem prior_probability (C : Data d) : IsProbabilityMeasure (ref C) :=
  gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))

end
end ColdStartV13.V0106NativeSourceEntropy
