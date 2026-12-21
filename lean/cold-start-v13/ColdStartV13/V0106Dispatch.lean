import ColdStartV13.V0106Isometry
import ColdStartV13.V0106Tape
import ColdStartV13.V13OriginalDispatch
import ColdStartV13.VisitDriverAffineLaw
import ColdStartV13.VisitDriverMeasurable
import ColdStartV13.VisitDriverDecoderNoise

/-! Exact identification of the executable moderate branch in the generic
dispatcher with the actual canonical-coordinate Gaussian driver. The basis
used by the dispatcher is arbitrary, so equality is a pushforward through
its coordinate isometry, not a definitional identification of the bases. -/
namespace ColdStartV13.V0106Dispatch

open Set MeasureTheory Real WithLp InnerProductSpace
open ColdStartV13.VisitDriverReadout
open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitScheduledActualOutput
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitController
open ColdStartV13.ConditionDispatch ColdStartV13.V13OriginalDispatch
open ColdStartV13.V13OriginalNormalization ColdStartV13.V0106Tape
open ColdStartV13.V0106Isometry ColdStartV13.GibbsCurvature
open ColdStartV13.VisitDriverAffineLaw ColdStartV13.VisitDriverMeasurable
open ColdStartV13.VisitDriverDecoderNoise
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E
local notation "B" => OrthonormalBasis.repr (stdOrthonormalBasis ℝ E)

/-- No measurability input remains for a smooth-gradient manuscript instance. -/
theorem actual_output_measurable {d : ℕ} {U : Space d → ℝ} {L₀ : NNReal}
    (hLip : LipschitzWith L₀ (gradient U)) (xstar : Space d) {A : ℕ}
    (hA : 3 ≤ A) (ε κ : ℝ) :
    Measurable (fun ω : Realization d => toLp 2
      ((scheduledRun A ε κ L₀ xstar.ofLp (originalGradientCoords U) (source ω)).value.1)) := by
  obtain ⟨hT, hLeaf⟩ := scheduled_validity hLip xstar hA ε κ
  apply scheduled_output_measurable A ε κ L₀ xstar.ofLp (originalGradientCoords U)
    (scheduled_depth_pos A hA d ε) hT
  exact decoderMap_measurable _ _ _ _ _ hLeaf


omit [MeasurableSpace E] [BorelSpace E] in
/-- The transported gradient callback agrees on every input, not just in law. -/
theorem oracle_in_basis {U : E → ℝ} (hD : Differentiable ℝ U) :
    originalGradientCoords (U ∘ (B).symm) = coordinateOracle (gradient U) := by
  funext x
  unfold originalGradientCoords coordinateOracle coords fromCoords
  rw [isometry_gradient (B).symm hD]
  rfl

/-- This is an equality of the complete output distributions, including the
actual addressed randomness and the choice of coordinates used for the oracle. -/
theorem moderateLaw_eq_pushforward {U : E → ℝ} (hD : Differentiable ℝ U)
    (hG : LipschitzWith 1 (gradient U)) {A : ℕ} (hA : 3 ≤ A) (ε κ : ℝ) :
    moderateLaw U A ε κ = (actualOutput (U ∘ (B).symm) 0 1 A ε κ).map (B).symm := by
  have hV := isometry_gradient_lipschitz (B).symm hD hG
  have hM := actual_output_measurable hV 0 hA ε κ
  have hM' : Measurable (fun ω : Realization Dim => toLp 2
      ((scheduledRun A ε κ (1:ℝ) ((0:Space Dim).ofLp) (originalGradientCoords (U ∘ (B).symm)) (source ω)).value.1)) := by
    simpa only [NNReal.coe_one] using hM
  unfold moderateLaw actualOutput
  rw [Measure.map_map (B).symm.continuous.measurable hM', oracle_in_basis hD]
  rfl

theorem moderateLaw_tv_eq_canonical {U : E → ℝ} (hD : Differentiable ℝ U)
    (hG : LipschitzWith 1 (gradient U)) {A : ℕ} (hA : 3 ≤ A) (ε κ : ℝ) :
    eventTV (moderateLaw U A ε κ) (gibbs U) =
      eventTV (actualOutput (U ∘ (B).symm) 0 1 A ε κ) (gibbs (U ∘ (B).symm)) := by
  rw [moderateLaw_eq_pushforward hD hG hA, ← isometry_gibbs (B).symm U]
  exact eventTV_map_equiv (B).symm.toHomeomorph.toMeasurableEquiv _ _

omit [MeasurableSpace E] [BorelSpace E] in
/-- The original-coordinate canonical driver is the normalized canonical
driver followed by the same affine map as in the dispatcher. Both drivers
use identical callback values on each normalized query. -/
theorem canonical_affine_law {U : E → ℝ} (hD : Differentiable ℝ U)
    {L : ℝ≥0} (hG : LipschitzWith L (gradient U)) (p : E)
    {A : ℕ} (hA : 3 ≤ A) (ε κ : ℝ) :
    actualOutput (U ∘ (B).symm) (B p) L A ε κ =
      (actualOutput ((normalized U p L) ∘ (B).symm) 0 1 A ε κ).map (affine (B p) L) := by
  let s := depthExponent A (size Dim ε)
  let K := 2^s
  let raw := originalGradientCoords (U ∘ (B).symm)
  have hT := scheduled_validity (isometry_gradient_lipschitz (B).symm hD hG) (B p) hA ε κ
  have ha : 0 ≤ a A K := (a_pos (Nat.one_le_pow s 2 (by decide))).le
  have h := actual_driver_law_affine A ε κ L (B p).ofLp raw
    (scheduled_depth_pos A hA Dim ε) ha hT.1 (decoderMap_measurable _ _ _ _ _ hT.2)
  have hcb : (fun y => (normalizedOracleRun (B p).ofLp (√(L:ℝ))⁻¹ raw y).value) =
      originalGradientCoords ((normalized U p L) ∘ (B).symm) := by
    unfold raw
    rw [oracle_in_basis hD, oracle_in_basis (normalized_diff hD p L)]
    exact funext (normalizationRun_value hD p L)
  rw [hcb] at h
  exact h

/-- Exact law identity in the moderate branch of the unnormalized top-level
program. There is no probabilistic accuracy or comparison assumption here. -/
theorem originalLaw_eq_actualOutput {U : E → ℝ} (hD : Differentiable ℝ U)
    {L : ℝ≥0} (hL : 0 < L) (hG : LipschitzWith L (gradient U)) (p : E)
    {A : ℕ} (hA : 3 ≤ A) (ε m : ℝ)
    (hbranch : (L:ℝ)/m ≤ size Dim ε ^ thresholdPower) :
    originalLaw U A ε m L p =
      (actualOutput (U ∘ (B).symm) (B p) L A ε ((L:ℝ)/m)).map (B).symm := by
  rw [originalLaw, dispatchLaw, ite_eq_right (not_lt.mpr hbranch),
    moderateLaw_eq_pushforward (normalized_diff hD p L) (normalized_gradient_lip hD hL hG p) hA,
    canonical_affine_law hD hG p hA]
  rw [Measure.map_map (affine_continuous p L).measurable (B).symm.continuous.measurable,
      Measure.map_map (B).symm.continuous.measurable (affine_continuous (B p) L).measurable]
  congr 1
  funext z
  simp only [Function.comp_apply, affine, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]

theorem originalLaw_tv_eq_actualOutput {U : E → ℝ} (hD : Differentiable ℝ U)
    {L : ℝ≥0} (hL : 0 < L) (hG : LipschitzWith L (gradient U)) (p : E)
    {A : ℕ} (hA : 3 ≤ A) (ε m : ℝ)
    (hbranch : (L:ℝ)/m ≤ size Dim ε ^ thresholdPower) :
    eventTV (originalLaw U A ε m L p) (gibbs U) =
      eventTV (actualOutput (U ∘ (B).symm) (B p) L A ε ((L:ℝ)/m)) (gibbs (U ∘ (B).symm)) := by
  rw [originalLaw_eq_actualOutput hD hL hG p hA ε m hbranch, ← isometry_gibbs (B).symm U]
  exact eventTV_map_equiv (B).symm.toHomeomorph.toMeasurableEquiv _ _

end
end ColdStartV13.V0106Dispatch

#assert_standard_axioms ColdStartV13.V0106Dispatch.moderateLaw_tv_eq_canonical

#assert_standard_axioms ColdStartV13.V0106Dispatch.originalLaw_eq_actualOutput
#assert_standard_axioms ColdStartV13.V0106Dispatch.originalLaw_tv_eq_actualOutput
