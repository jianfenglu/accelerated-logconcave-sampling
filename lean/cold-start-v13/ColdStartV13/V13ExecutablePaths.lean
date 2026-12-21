import ColdStartV13.V13OriginalDispatch
import ColdStartV13.ConditionDispatchTape

/-! Bind the actual original-gradient execution to the literal two source
programs on each supplied Gaussian tape. Accuracy is not assumed here. -/
namespace ColdStartV13.V13ExecutablePaths
open Real InnerProductSpace
open ColdStartV13.Precision ColdStartV13.VisitController ColdStartV13.VisitArithmetic
open ColdStartV13.VisitScheduledDriver ColdStartV13.FallbackDenseUpdate
open ColdStartV13.V13FallbackScalarTape ColdStartV13.FallbackChargedSearch
open ColdStartV13.ConditionDispatch ColdStartV13.ConditionDispatchTape
open ColdStartV13.V13OriginalNormalization ColdStartV13.V13OriginalDispatch
open ColdStartV13.FallbackDenseSearch ColdStartV13.ConditionSplitAbsorption ColdStartV13.V13LargeConditionFallback
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "Dim" => Module.finrank ℝ E

theorem dispatch_path_moderate (U : E→ℝ) (A : ℕ) {κ ε : ℝ}
    (hsmall : κ ≤ size Dim ε^thresholdPower) (md : Supply Dim) (x : E) (l : List E) :
    fromCoords ((run A ε κ (coordinateOracle (gradient U)) md (coords x) (l.map coords)).value.sample) =
      fromCoords ((scheduledRun A ε κ 1 0 (coordinateOracle (gradient U)) md).value.1) := by
  simp only [run,Exec.thenDo,dispatchRun_exact,decide_eq_false (not_lt_of_ge hsmall),
    Bool.false_eq_true,ite_false,Exec.pure]

/-- Exact branch readout with the input gradient, normalization, original
mode and the common operation trace. The large branch needs only the
actual independent Gaussian tape produced for that branch; a moderate
run ignores the fallback inputs. -/
theorem original_run_exact_branches {U : E→ℝ} (hD : Differentiable ℝ U)
    (A : ℕ) (ε m L : ℝ) (p : E) (md : Supply Dim) (x : E) (l : List E) :
    let V := normalized U p L
    let κ := L/m
    fromCoords ((originalRun A ε m L (coords p) (coordinateOracle (gradient U)) md
      (coords x) (l.map coords)).value.sample) =
      affine p L (if size Dim ε^thresholdPower < κ then (fallbackDrawPath V κ ε x l).2
        else fromCoords ((scheduledRun A ε κ 1 0 (coordinateOracle (gradient V)) md).value.1)) := by
  intro V κ
  obtain ⟨h,_,_,_⟩ := originalRun_realized hD A ε m L p md x l
  rw [h,fromCoords_coords]
  by_cases hb : size Dim ε^thresholdPower < κ
  · rw [ite_eq_left hb,dispatch_path_big (normalized_diff hD p L) A hb]
  · rw [ite_eq_right hb,dispatch_path_moderate V A (le_of_not_gt hb)]

end
end ColdStartV13.V13ExecutablePaths

#print axioms ColdStartV13.V13ExecutablePaths.dispatch_path_moderate
#print axioms ColdStartV13.V13ExecutablePaths.original_run_exact_branches
