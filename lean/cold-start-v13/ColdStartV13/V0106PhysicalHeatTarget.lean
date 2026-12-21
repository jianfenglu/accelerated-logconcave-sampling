import ColdStartV13.V0106SeedPrior
import ColdStartV13.ModerateInitializationEntropy
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0106NativeSourceEntropy
open MeasureTheory ClockScheduledHstarPrice VisitImpulseNativeRootAvLog
open GibbsCurvature ModerateInitializationEntropy HeatTail
noncomputable section
variable {d : ℕ}

/-- Exact target law and regularization used by the native clock and the
kinetic recurrence. -/
theorem physical_heat_target (C : Data d) :
    heatLaw (ref C) 1 = gibbs (J (scaledPotential C.U C.a)) :=
  (heat_potential_density (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))).2.2

end
end ColdStartV13.V0106NativeSourceEntropy

#assert_standard_axioms ColdStartV13.V0106NativeSourceEntropy.physical_heat_target
