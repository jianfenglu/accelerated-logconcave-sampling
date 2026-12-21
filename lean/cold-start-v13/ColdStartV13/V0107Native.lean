import ColdStartV13.V0107Theorem
import ColdStartV13.V0107Literal
import ColdStartV13.V0107NativeCost

/-! Canonical Euclidean API: a gradient query receives and returns the user's
literal coordinate vectors. No runtime multiplication by an arbitrary
orthonormal change of basis is hidden in the query counter. The chart is
used solely in the correctness proof transporting the abstract driver. -/
namespace ColdStartV13.V0107Native
open Real Set InnerProductSpace MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitController ColdStartV13.VisitArithmetic ColdStartV13.VisitGaussianSupply
open ColdStartV13.FallbackGaussianTape ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch
open ColdStartV13.V13OriginalNormalization ColdStartV13.V13OriginalDispatch ColdStartV13.ConditionDispatch
open ColdStartV13.V0107Cost ColdStartV13.V0107Theorem ColdStartV13.V0107ChangeTape ColdStartV13.V0106Isometry
open ColdStartV13.V13LargeConditionFallback ColdStartV13.FallbackScheduleExecution
open ColdStartV13.Precision ColdStartV13.GibbsCurvature ColdStartV13.ConditionSplitAbsorption
open scoped NNReal

noncomputable section
def NativeGuarantees {d : ℕ} (W : X d → ℝ) (p : X d) (A : ℕ) (ε m L : ℝ) : Prop :=
  let r := program (rawGradient W) p.ofLp A ε m L
  let out := fun w => toLp 2 (r w).value.sample
  let u := size d ε
  let b := finalConstant A*√(L/m)*exp (finalConstant A*√(log u*log (log u)))
  Measurable out ∧ TVTransfer.eventTV ((gaussianInput d ε m L).map out) (gibbs W) ≤ ε ∧
    ∀ w, ((r w).value.queries : ℝ) ≤ b ∧
      (((r w).tape.length + (r w).value.gradientAdapter : ℕ):ℝ) ≤ 9*(d:ℝ)*b

section Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "Dim" => Module.finrank ℝ E
local notation "B" => OrthonormalBasis.repr (stdOrthonormalBasis ℝ E)

set_option maxHeartbeats 600000 in
theorem native_of_guarantees {W : X Dim → ℝ} (hD : Differentiable ℝ W)
    (p : X Dim) (A : ℕ) (ε m L : ℝ)
    (H : Guarantees (W ∘ B) ((B).symm p) A ε m L) : NativeGuarantees W p A ε m L := by
  let U := W ∘ B
  let E₀ := execute U ((B).symm p) A ε m L
  let y : Input U ((B).symm p) ε m L → E := fun w => fromCoords (E₀ w).value.sample
  let G := program (rawGradient W) p.ofLp A ε m L
  let z : RawInput Dim ε m L → X Dim := fun w => toLp 2 (G w).value.sample
  let μ := inputLaw U ((B).symm p) ε m L
  let γ := gaussianInput Dim ε m L
  let J := chartInput W p ε m L
  have hJ : MeasurePreserving J γ μ :=
    (MeasurePreserving.id (baseMeasure Dim)).prod (gaussian_tape_isometry (B).symm (count Dim ε m L))
  have hym : MeasurePreserving y μ (originalLaw U A ε m L ((B).symm p)) := H.1
  have hB : MeasurePreserving B (μ.map y) ((μ.map y).map B) := ⟨(B).continuous.measurable,rfl⟩
  have hy : MeasurePreserving y μ (μ.map y) := ⟨hym.measurable,rfl⟩
  have heq : z = B ∘ y ∘ J := by
    funext w
    change toLp 2 (G w).value.sample = B (fromCoords (E₀ (J w)).value.sample)
    rw [show E₀ (J w) = G w from chart_trace hD p A ε m L w]
    exact ((B).apply_symm_apply _).symm
  have hz : MeasurePreserving z γ ((μ.map y).map B) := heq.symm ▸ (hB.comp (hy.comp hJ))
  refine ⟨hz.measurable,?_,?_⟩
  · change TVTransfer.eventTV (γ.map z) (gibbs W) ≤ ε
    rw [hz.map_eq,← isometry_gibbs B W]
    change TVTransfer.eventTV ((μ.map y).map (B).toHomeomorph.toMeasurableEquiv)
      ((gibbs U).map (B).toHomeomorph.toMeasurableEquiv) ≤ ε
    rw [eventTV_map_equiv]
    exact H.2.1
  · intro w
    have hw := H.2.2 (J w)
    rw [chart_trace hD p A ε m L w] at hw
    exact hw

/-- All large-condition input instances in this dimension, in literal coordinates. -/
def LargePromise (d : ℕ) : Prop :=
  ∀ {W : X d → ℝ}, Differentiable ℝ W → ∀ A : ℕ, 16*(thresholdPower+10) ≤ A → ∀ {m L : ℝ≥0},
  0 < m → StrongConvexOn univ (m:ℝ) W → LipschitzWith L (gradient W) →
  ∀ p : X d, (∀ x, W p ≤ W x) → 1 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/4 →
  size d ε^thresholdPower < (L:ℝ)/m → NativeGuarantees W p A ε m L

private theorem large_in_chart : LargePromise Dim := by
  intro W hD A hA m L hm hSC hG p hp hd ε hε he hbig
  have hD' : Differentiable ℝ (W ∘ B) := hD.comp (B).differentiable
  apply native_of_guarantees hD p A ε m L
  refine large_condition_all_runs hD' A hA hm (isometry_strong B hSC)
    (isometry_gradient_lipschitz B hD hG) ((B).symm p) ?_ hd hε he hbig
  intro x
  simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using hp (B x)

end Chart

/-- No auxiliary Hilbert space or computational basis transforms in the API. -/
theorem native_large_condition (d : ℕ) : LargePromise d := by
  have h : LargePromise (Module.finrank ℝ (X d)) := @large_in_chart (X d) _ _ _ _ _ _
  rwa [finrank_euclideanSpace_fin] at h

end
end ColdStartV13.V0107Native

#assert_standard_axioms ColdStartV13.V0107Native.native_of_guarantees
#assert_standard_axioms ColdStartV13.V0107Native.native_large_condition
