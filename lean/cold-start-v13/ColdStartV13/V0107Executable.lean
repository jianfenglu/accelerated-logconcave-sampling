import ColdStartV13.V13ExecutablePaths
import ColdStartV13.VisitDriverMeasurableCore
import ColdStartV13.VisitDriverDecoderNoise
import ColdStartV13.V0107Cost
import ColdStartV13.V0107Fallback
import ColdStartV13.V0106Tape

/-! Same-execution law and resource accounting for the original oracle.
The product tape is a probability space: unopened slots do not count as
algorithmic draws. On each branch the program reads its own charged tape.
No assertion of moderate-branch TV accuracy is made by the denotation. -/
namespace ColdStartV13.V0107Executable
open ColdStartV13.VisitDriverReadout ColdStartV13.VisitDriverMeasurable ColdStartV13.VisitDriverDecoderNoise
open Real MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitDriverTape ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitScheduleArithmetic
open ColdStartV13.VisitFullArithmeticCore ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitArithmetic
open ColdStartV13.VisitVectorArithmetic ColdStartV13.VisitController ColdStartV13.VisitRoutingArithmetic
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitArrayConditioning
open ColdStartV13.V0106Tape ColdStartV13.V0107Cost ColdStartV13.V0107Fallback
open ColdStartV13.Precision
open scoped ENNReal ProbabilityTheory
noncomputable section

open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch ColdStartV13.FallbackChargedSearch
open ColdStartV13.ConditionDispatch ColdStartV13.ConditionDispatchTape ColdStartV13.ConditionSplitAbsorption
open ColdStartV13.V13OriginalNormalization ColdStartV13.V13OriginalDispatch ColdStartV13.V13ExecutablePaths
open ColdStartV13.V13LargeConditionFallback ColdStartV13.FallbackGaussianTape ColdStartV13.ConditionSplitBounds
open ColdStartV13.GibbsCurvature InnerProductSpace Set
open scoped RealInnerProductSpace NNReal

set_option maxHeartbeats 600000
set_option maxRecDepth 2000

open ColdStartV13.VisitControllerMeasurable ColdStartV13.ApproxLMCTransfer
open ColdStartV13.FallbackScheduleExecution ColdStartV13.FallbackQueryAccounting
open ColdStartV13.V13FallbackTransport ColdStartV13.V13RoundingCertificates
open ColdStartV13.RoundingCapExecution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "Dim" => Module.finrank ℝ E

local notation "B" => stdOrthonormalBasis ℝ E

/-- No measurable-readout assumption: the measurable coordinate callback is
propagated through the production controller and decoder. -/
theorem moderate_path_preserving {V : E → ℝ} (hgV : Measurable (gradient V))
    (A : ℕ) (hA : 3 ≤ A) (ε κ : ℝ) :
    MeasurePreserving (fun w : Realization Dim => fromCoords
      ((scheduledRun A ε κ 1 0 (coordinateOracle (gradient V)) (source w)).value.1))
      (baseMeasure Dim) (moderateLaw V A ε κ) := by
  let raw := coordinateOracle (gradient V)
  have hr : Measurable raw :=
    (WithLp.measurable_ofLp 2 (Vec Dim)).comp ((B).repr.continuous.measurable.comp
      (hgV.comp ((B).repr.symm.continuous.measurable.comp (WithLp.measurable_toLp 2 (Vec Dim)))))
  let s := depthExponent A (size Dim ε)
  let K := 2^s
  let p := s*A
  let k := K/2-1
  let c := √(a A K/1)
  let g := fun x => (normalizedOracleRun (0:Vec Dim) c raw x).value
  have hg : Measurable g := by
    simp only [g, normalizedOracleRun_exact]
    have hArg : Measurable (fun x : Vec Dim => 0+c • x) := by fun_prop
    exact measurable_fixed_smul (hr.comp hArg) c
  have hp : 1 ≤ p := scheduled_depth_pos A hA _ _
  have hm := scheduled_output_measurable A ε κ 1 (0:Vec Dim) raw hp
    (implementedStep_measurable hp _ _ _ _ hg)
    (decoderMap_measurable _ _ _ _ _ (bareLeaf_measurable _ _ _ hg))
  exact ⟨(B).repr.symm.continuous.measurable.comp hm,rfl⟩

/-- The law and all deterministic costs below are for this *same* execution.
These are denotation facts; no TV premise is needed for them. -/
theorem execute_preserving {U : E → ℝ} (hD : Differentiable ℝ U) (hgU : Measurable (gradient U))
    (p : E) (A : ℕ) (hA : 3 ≤ A) (ε m L : ℝ) :
    MeasurePreserving (fun w => fromCoords (execute U p A ε m L w).value.sample)
      (inputLaw U p ε m L) (originalLaw U A ε m L p) := by
  let V := normalized U p L
  let κ := L/m
  let N := tapeSteps U p ε m L
  have hgV : Measurable (gradient V) := by
    rw [show gradient V = _ from normalized_gradient hD p L]
    exact (hgU.comp (affine_continuous p L).measurable).const_smul _
  have hAffine : MeasurePreserving (affine p L) (dispatchLaw V A ε κ)
      (originalLaw U A ε m L p) := ⟨(affine_continuous p L).measurable,rfl⟩
  by_cases hbig : size Dim ε^thresholdPower < κ
  · have h := (fallback_path_preserving (normalized_diff hD p L) hgV κ ε).comp
        (measurePreserving_snd (μ:=baseMeasure Dim) (ν:=tapeLaw (E:=E) N))
    have hh : dispatchLaw V A ε κ = fallbackLaw V κ ε := ite_eq_left hbig
    rw [hh] at hAffine
    convert hAffine.comp h using 1
    funext w
    have hraw : size Dim ε^thresholdPower < L/m := hbig
    have H := original_run_exact_branches hD A ε m L p (source w.1) (initial N w.2) (draws N w.2)
    dsimp only at H
    rw [ite_eq_left hraw] at H
    dsimp only [execute,Function.comp_apply]
    exact H
    rfl
  · have h := (moderate_path_preserving hgV A hA ε κ).comp
        (measurePreserving_fst (μ:=baseMeasure Dim) (ν:=tapeLaw (E:=E) N))
    have hh : dispatchLaw V A ε κ = moderateLaw V A ε κ := ite_eq_right hbig
    rw [hh] at hAffine
    convert hAffine.comp h using 1
    funext w
    have hraw : ¬ size Dim ε^thresholdPower < L/m := hbig
    have H := original_run_exact_branches hD A ε m L p (source w.1) (initial N w.2) (draws N w.2)
    dsimp only at H
    rw [ite_eq_right hraw] at H
    dsimp only [execute,Function.comp_apply]
    exact H
    rfl

end
end ColdStartV13.V0107Executable

#assert_standard_axioms ColdStartV13.V0107Executable.moderate_path_preserving
#assert_standard_axioms ColdStartV13.V0107Executable.execute_preserving
