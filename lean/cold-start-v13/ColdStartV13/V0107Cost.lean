import ColdStartV13.V13OriginalDispatch
import ColdStartV13.FallbackGaussianTape
import ColdStartV13.StandardAxiomAudit

/-! The source carries the independent moderate and fallback tapes. An unused
coordinate is never drawn by the executable. Tape size is determined by the
published schedule; there is no tape-length side condition on an execution. -/
namespace ColdStartV13.V0107Cost
open Real MeasureTheory InnerProductSpace
open ColdStartV13.V13OriginalDispatch ColdStartV13.V13OriginalNormalization
open ColdStartV13.V13LargeConditionFallback ColdStartV13.FallbackGaussianTape
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver ColdStartV13.VisitArithmetic
open ColdStartV13.ConditionDispatch ColdStartV13.ConditionSplitAbsorption ColdStartV13.ConditionSplitBounds
open ColdStartV13.Precision ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
local notation "Dim" => Module.finrank ℝ E

/-- The source type itself uses only the public scalar inputs, not the
potential, a target value, a gradient query, or a rounding-search result. -/
abbrev tapeSteps (_U : E → ℝ) (_p : E) (ε m L : ℝ) : ℕ :=
  (FallbackScheduleExecution.paramsRun Dim (L/m) (ε/32)
    (fallbackPrecision Dim ε)).value.steps

/-- This public input length is exactly the fallback program's step count. -/
theorem tapeSteps_eq_setup (U : E → ℝ) (p : E) (ε m L : ℝ) :
    tapeSteps U p ε m L = (fallbackSetup (normalized U p L) (L/m) ε).2.steps := rfl

abbrev Input (U : E → ℝ) (p : E) (ε m L : ℝ) :=
  Realization Dim × Tape E (tapeSteps U p ε m L)

def execute (U : E → ℝ) (p : E) (A : ℕ) (ε m L : ℝ)
    (w : Input U p ε m L) : Exec (Run Dim) :=
  let n := tapeSteps U p ε m L
  originalRun A ε m L (coords p) (coordinateOracle (gradient U)) (source w.1)
    (coords (initial n w.2)) ((draws n w.2).map coords)

/-- Replacing the target by any potential with the same gradient changes
neither the returned point nor any charged operation. By construction
the inputs on the two sides are definitionally the same type. -/
theorem execute_gradient_only {U V : E → ℝ} (hg : gradient U = gradient V)
    (p : E) (A : ℕ) (ε m L : ℝ) (w : Input U p ε m L) :
    execute U p A ε m L w = execute V p A ε m L w := by
  unfold execute
  rw [hg]

/-- Unused fallback inputs can be replaced by a zero and an empty list:
the complete cost trace, not only the returned sample, stays identical.
The product-space representation does not prescribe opening those slots. -/
theorem moderate_skips_fallback (U : E → ℝ) (p : E) (A : ℕ) (ε m L : ℝ)
    (hsmall : L/m ≤ size Dim ε^thresholdPower) (w : Input U p ε m L) :
    execute U p A ε m L w =
      originalRun A ε m L (coords p) (coordinateOracle (gradient U)) (source w.1) 0 [] := by
  simp only [execute,originalRun,Exec.thenDo,opDiv,opSqrt,run,dispatchRun_exact,
    decide_eq_false (not_lt_of_ge hsmall), Bool.false_eq_true,ite_false]

/-- The complete fallback execution never observes the moderate tape. -/
theorem fallback_skips_moderate (U : E → ℝ) (p : E) (A : ℕ) (ε m L : ℝ)
    (hbig : size Dim ε^thresholdPower < L/m) (w : Input U p ε m L)
    (md : Supply Dim) :
    let n := tapeSteps U p ε m L
    execute U p A ε m L w =
      originalRun A ε m L (coords p) (coordinateOracle (gradient U)) md
        (coords (initial n w.2)) ((draws n w.2).map coords) := by
  intro n
  simp only [execute,originalRun,Exec.thenDo,opDiv,opSqrt,run,dispatchRun_exact,
    decide_eq_true hbig,ite_true,n]

theorem every_execution_budget {U : E → ℝ} (hD : Differentiable ℝ U)
    (p : E) (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A) {ε m L : ℝ}
    (hε : 0 < ε) (hk : 1 ≤ L/m) (hd : 1 ≤ Dim) (w : Input U p ε m L) :
    let u := size Dim ε
    let b := finalConstant A*√(L/m)*exp (finalConstant A*√(log u*log (log u)))
    let r := execute U p A ε m L w
    (r.value.queries : ℝ) ≤ b ∧ ((r.tape.length+r.value.gradientAdapter : ℕ):ℝ) ≤ 9*(Dim:ℝ)*b :=
  originalRun_budgets hD A hA hε hk hd p (source w.1) _ _ (fun _ => draws_length _ w.2)

variable [MeasurableSpace E] [BorelSpace E]

def inputLaw (U : E → ℝ) (p : E) (ε m L : ℝ) : Measure (Input U p ε m L) :=
  (baseMeasure Dim).prod (tapeLaw (tapeSteps U p ε m L))

instance inputLaw_probability (U : E → ℝ) (p : E) (ε m L : ℝ) :
    IsProbabilityMeasure (inputLaw U p ε m L) := by unfold inputLaw; infer_instance

end
end ColdStartV13.V0107Cost

#assert_standard_axioms ColdStartV13.V0107Cost.moderate_skips_fallback
#assert_standard_axioms ColdStartV13.V0107Cost.fallback_skips_moderate
#assert_standard_axioms ColdStartV13.V0107Cost.every_execution_budget
