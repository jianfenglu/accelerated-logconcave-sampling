import ColdStartV13.ComparisonMixedMoment
import ColdStartV13.ComparisonVarianceIgnore

/-! Actual integrability survives a history-dependent extra clock. -/
namespace ColdStartV13.ComparisonClockIntegrability
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.ComparisonMixedMoment ColdStartV13.ComparisonVarianceIgnore
open ColdStartV13.ComparisonSlopeKernel ColdStartV13.ComparisonEndpointKernels
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open scoped ENNReal
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem actual_clock_forceGap_integrable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (clock : Kernel (HistoryLength j) ℝ) [IsMarkovKernel clock]
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ} {C : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    Integrable (fun z : HistoryLengthVariance j×Space d => historyForceGap F n ξ j V (z.1.1,z.2))
      ((lengthParametersLaw j ⊗ₘ clock) ⊗ₘ
        (historySlopeKernel F n ξ j).fst.comap Prod.fst measurable_fst) :=
  integrable_dropUnusedCondition _ clock _
    (actual_mixed_forceGap_integrable F n ξ j hV hm hSC hLip)

end
end ColdStartV13.ComparisonClockIntegrability
