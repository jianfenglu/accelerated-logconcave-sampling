import ColdStartV13.V0107Executable

/-! The exact interface to Theorem 1. The moderate analytic estimate is
explicit in the general assembly; the large-condition theorem below has
no such premise. Measurability, pushforward, scalar bill and query bill
refer to one executable on one input law. -/
namespace ColdStartV13.V0107Theorem
open Real MeasureTheory Set InnerProductSpace
open ColdStartV13.Precision ColdStartV13.V0107Cost ColdStartV13.V0107Executable
open ColdStartV13.V13OriginalNormalization ColdStartV13.V13OriginalDispatch
open ColdStartV13.FallbackDenseSearch ColdStartV13.ConditionDispatch
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.GibbsCurvature
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "Dim" => Module.finrank ℝ E

def Guarantees (U : E → ℝ) (p : E) (A : ℕ) (ε m L : ℝ) : Prop :=
  let r := execute U p A ε m L
  let out : Input U p ε m L → E := fun w => fromCoords (r w).value.sample
  let μ := inputLaw U p ε m L
  let u := size Dim ε
  let b := finalConstant A*√(L/m)*exp (finalConstant A*√(log u*log (log u)))
  MeasurePreserving out μ (originalLaw U A ε m L p) ∧
    TVTransfer.eventTV (μ.map out) (gibbs U) ≤ ε ∧
    ∀ w, ((r w).value.queries : ℝ) ≤ b ∧
      (((r w).tape.length + (r w).value.gradientAdapter : ℕ) : ℝ) ≤ 9*(Dim:ℝ)*b

/-- After unconditional resource accounting and measurable denotation,
exactly one obligation remains: accuracy of this particular output law. -/
theorem all_runs_iff_original_accuracy {U : E → ℝ} (hD : Differentiable ℝ U)
    (hg : Measurable (gradient U)) (p : E) (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A)
    {ε m L : ℝ} (hε : 0 < ε) (hk : 1 ≤ L/m) (hd : 1 ≤ Dim) :
    Guarantees U p A ε m L ↔ TVTransfer.eventTV (originalLaw U A ε m L p) (gibbs U) ≤ ε := by
  have h := execute_preserving hD hg p A (by omega) ε m L
  constructor
  · intro H
    have ht := H.2.1
    rw [h.map_eq] at ht
    exact ht
  · intro ht
    refine ⟨h,?_,fun w => every_execution_budget hD p A hA hε hk hd w⟩
    rw [h.map_eq]
    exact ht

theorem all_runs_of_moderate_accuracy {U : E → ℝ} (hD : Differentiable ℝ U)
    (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A) {m L : ℝ≥0}
    (hm : 0 < m) (hU : StrongConvexOn univ (m:ℝ) U) (hG : LipschitzWith L (gradient U))
    (p : E) (hmode : ∀ x, U p ≤ U x) (hd : 1 ≤ Dim) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4)
    (moderateAccuracy : (L:ℝ)/m ≤ size Dim ε^thresholdPower →
      TVTransfer.eventTV (moderateLaw (normalized U p L) A ε ((L:ℝ)/m))
        (gibbs (normalized U p L)) ≤ ε) :
    Guarantees U p A ε m L := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  have hmL := original_condition_ge_one hU hD hG
  have hκ : 1 ≤ (L:ℝ)/m := (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).2
    (by simpa only [one_mul] using hmL)
  apply (all_runs_iff_original_accuracy hD hG.continuous.measurable p A hA hε hκ hd).2
  exact originalLaw_tv_given_moderate hD A hm hU hG p hmode hd hε he moderateAccuracy

/-- Unconditional large-κ instance of the manuscript theorem: no premises
about the output law, costs, controller or Gaussian tape. -/
theorem large_condition_all_runs {U : E → ℝ} (hD : Differentiable ℝ U)
    (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A) {m L : ℝ≥0}
    (hm : 0 < m) (hU : StrongConvexOn univ (m:ℝ) U) (hG : LipschitzWith L (gradient U))
    (p : E) (hmode : ∀ x, U p ≤ U x) (hd : 1 ≤ Dim) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4)
    (hlarge : size Dim ε^thresholdPower < (L:ℝ)/m) :
    Guarantees U p A ε m L :=
  all_runs_of_moderate_accuracy hD A hA hm hU hG p hmode hd hε he
    (fun hsmall => False.elim ((not_lt_of_ge hsmall) hlarge))

end
end ColdStartV13.V0107Theorem

#assert_standard_axioms ColdStartV13.V0107Theorem.all_runs_iff_original_accuracy
#assert_standard_axioms ColdStartV13.V0107Theorem.all_runs_of_moderate_accuracy
#assert_standard_axioms ColdStartV13.V0107Theorem.large_condition_all_runs
