import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVariance
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurable history-dependent uniform variance averages. -/
namespace ColdStartV13.KineticHistoryVarianceAverage
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.KineticVariance
open scoped MeasureTheory
noncomputable section

theorem measurable_history_avg {S : Type*} [MeasurableSpace S]
    {q : S×ℝ→ℝ} (hq : Measurable q) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun s : S => avg T (fun u => q (s,u))) := by
  have hI : StronglyMeasurable (fun s : S => ∫ u : ℝ, q (s,u) ∂(volume.restrict (Ioc 0 T))) :=
    hq.stronglyMeasurable.integral_prod_right'
  have hEq : (fun s : S => avg T (fun u => q (s,u))) =
      fun s : S => (∫ u : ℝ, q (s,u) ∂(volume.restrict (Ioc 0 T)))/T := by
    funext s
    rw [avg,intervalIntegral.integral_of_le hT]
  rw [hEq]
  exact hI.measurable.div_const T

end
end ColdStartV13.KineticHistoryVarianceAverage

#print axioms ColdStartV13.KineticHistoryVarianceAverage.measurable_history_avg

#assert_standard_axioms ColdStartV13.KineticHistoryVarianceAverage.measurable_history_avg
