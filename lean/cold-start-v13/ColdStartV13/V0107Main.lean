import ColdStartV13.V0107Native

/-! Exact final consumer: discharge V01.06 for the named original
dispatcher law and one gets the complete manuscript theorem on the native
coordinate program. Neither an arbitrary output distribution, a pathwise
cost hypothesis nor an identification of executables is a premise. -/
namespace ColdStartV13.V0107Main
open Real Set InnerProductSpace MeasureTheory
open scoped NNReal
open ColdStartV13.V0107Native ColdStartV13.V0107Theorem ColdStartV13.V0106Isometry
open ColdStartV13.V13OriginalDispatch ColdStartV13.V13OriginalNormalization
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.ConditionDispatch ColdStartV13.GibbsCurvature
noncomputable section

/-- The accuracy obligation for precisely the law in V01.06. -/
def OriginalAccuracy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (A : ℕ) : Prop :=
  ∀ (U : E → ℝ), Differentiable ℝ U → ∀ {m L : ℝ≥0}, 0 < m →
    StrongConvexOn univ (m:ℝ) U → LipschitzWith L (gradient U) →
    ∀ p : E, (∀ x, U p ≤ U x) → 1 ≤ Module.finrank ℝ E →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/4 → TVTransfer.eventTV (originalLaw U A ε m L p) (gibbs U) ≤ ε

/-- The exact native result with a measurable gradient-only output of TV ≤ ε
and the uniform two resource bounds on every input tape. -/
def NativeMain (A d : ℕ) : Prop :=
  ∀ (W : X d → ℝ), Differentiable ℝ W → ∀ {m L : ℝ≥0}, 0 < m →
    StrongConvexOn univ (m:ℝ) W → LipschitzWith L (gradient W) →
    ∀ p : X d, (∀ x, W p ≤ W x) → 1 ≤ d →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/4 → NativeGuarantees W p A ε m L

section Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "Dim" => Module.finrank ℝ E
local notation "B" => OrthonormalBasis.repr (stdOrthonormalBasis ℝ E)

private theorem main_at_rank (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A)
    (h06 : OriginalAccuracy E A) : NativeMain A Dim := by
  intro W hD m L hm hSC hLip p hmode hd ε hε hUpper
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  have hD' : Differentiable ℝ (W ∘ B) := hD.comp (B).differentiable
  have hSC' := isometry_strong B hSC
  have hLip' := isometry_gradient_lipschitz B hD hLip
  have hmode' (x : E) : (W ∘ B) ((B).symm p) ≤ (W ∘ B) x := by
    simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using hmode (B x)
  have hk : 1 ≤ (L:ℝ)/m := (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).2
    (by simpa only [one_mul] using original_condition_ge_one hSC' hD' hLip')
  apply native_of_guarantees hD p A ε m L
  exact (all_runs_iff_original_accuracy hD' hLip'.continuous.measurable ((B).symm p) A hA hε hk hd).2
    (h06 _ hD' hm hSC' hLip' _ hmode' hd hε hUpper)
end Chart

theorem full_native_main_of_V0106 (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A)
    (h06 : ∀ d : ℕ, OriginalAccuracy (X d) A) (d : ℕ) : NativeMain A d := by
  have h : NativeMain A (Module.finrank ℝ (X d)) := main_at_rank A hA (h06 d)
  rwa [finrank_euclideanSpace_fin] at h

/-- The numerical choice of algorithm and its positive universal cost
constant both precede every dimension, input potential and error tolerance. -/
theorem calibrated_native_main_of_V0106
    (h06 : ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ d : ℕ, OriginalAccuracy (X d) A) :
    ∃ A : ℕ, 0 < finalConstant A ∧ ∀ d : ℕ, NativeMain A d := by
  obtain ⟨A₀,h06⟩ := h06
  let A := max A₀ (16*(thresholdPower+10))
  refine ⟨A,?_,full_native_main_of_V0106 A (le_max_right _ _) (h06 A (le_max_left _ _))⟩
  unfold finalConstant
  apply lt_of_lt_of_le ?_ (le_max_left _ _)
  have hpos : 0 < combinedCoefficient := lt_of_lt_of_le zero_lt_one (combinedCoefficient_ge 1 (by norm_num))
  positivity

end
end ColdStartV13.V0107Main

#assert_standard_axioms ColdStartV13.V0107Main.full_native_main_of_V0106

#assert_standard_axioms ColdStartV13.V0107Main.calibrated_native_main_of_V0106
