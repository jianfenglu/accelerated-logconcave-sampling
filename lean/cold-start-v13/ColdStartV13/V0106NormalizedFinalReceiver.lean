import ColdStartV13.V0106Dispatch
import ColdStartV13.V0107Main

/-! The only analytic input here is TV of the actual scheduled canonical
coordinate program for a normalized potential, on its moderate branch.
Both the large-condition branch and the two every-tape costs come from
their existing unconditional proofs. This is a receiver, not a certificate
of the antecedent. -/
namespace ColdStartV13.V0106NormalizedFinalReceiver
open Set MeasureTheory InnerProductSpace
open VisitArrayConditioning VisitScheduledActualOutput V0106Isometry V0106Dispatch
open V13OriginalNormalization V13OriginalDispatch V0107Native V0107Main V0107Theorem
open GibbsCurvature ConditionSplitAbsorption ConditionDispatch Precision
open scoped NNReal
noncomputable section

def CanonicalModerate (A : ℕ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (W : Space d → ℝ), Differentiable ℝ W →
    LipschitzWith 1 (gradient W) → ∀ {κ : ℝ}, 1 ≤ κ →
    StrongConvexOn univ κ⁻¹ W → W 0 = 0 → (∀ x, W 0 ≤ W x) →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/4 → κ ≤ size d ε ^ thresholdPower →
    TVTransfer.eventTV (actualOutput W 0 1 A ε κ) (gibbs W) ≤ ε

set_option maxRecDepth 2500 in
/-- Transport the one normalized physical output bound to the complete
original dispatcher (including nonzero mode and nonunit smoothness).
The threshold split, fallback and original-coordinate affine correction are
proved, not requirements on the caller. -/
theorem original {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : ℕ} (hA : 3 ≤ A) (hCan : CanonicalModerate A) : OriginalAccuracy E A := by
  intro U hD m L hm hSC hLip p hmode hd ε hε hu
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  let d := Module.finrank ℝ E
  let B := (stdOrthonormalBasis ℝ E).repr
  let κ := (L:ℝ)/(m:ℝ)
  let V := normalized U p L
  let W := V ∘ B.symm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmL : (m:ℝ) ≤ L := original_condition_ge_one hSC hD hLip
  have hL : 0 < L := by exact_mod_cast hm'.trans_le hmL
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hk : 1 ≤ κ := (le_div_iff₀ hm').mpr (by simpa only [one_mul] using hmL)
  have hVd : Differentiable ℝ V := normalized_diff hD p L
  have hVg : LipschitzWith 1 (gradient V) := normalized_gradient_lip hD hL hLip p
  have hVc : StrongConvexOn univ κ⁻¹ V := by
    dsimp only [κ]
    rw [inv_div]
    exact normalized_strong hSC hL' p
  have hWc : StrongConvexOn univ κ⁻¹ W := isometry_strong B.symm hVc
  have hWd : Differentiable ℝ W := hVd.comp B.symm.toContinuousLinearEquiv.differentiable
  have hWg : LipschitzWith 1 (gradient W) := isometry_gradient_lipschitz B.symm hVd hVg
  have hW0 : W 0 = 0 := by
    change normalized U p L (B.symm 0) = 0
    rw [map_zero, normalized_zero]
  have hWm (x) : W 0 ≤ W x := by
    rw [hW0]
    exact normalized_nonneg hmode L (B.symm x)
  apply originalLaw_tv_given_moderate hD A hm hSC hLip p hmode hd hε hu
  intro hb
  rw [moderateLaw_tv_eq_canonical hVd hVg hA]
  exact hCan d hd W hWd hWg hk hWc hW0 hWm hε hu hb

theorem native
    (hCan : ∃ Amin : ℕ, ∀ A, Amin ≤ A → CanonicalModerate A) :
    ∃ A : ℕ, 0 < finalConstant A ∧ ∀ d : ℕ, NativeMain A d := by
  apply calibrated_native_main_of_V0106
  obtain ⟨Amin,H⟩ := hCan
  refine ⟨max 3 Amin, ?_⟩
  intro A hA d
  exact original ((le_max_left _ _).trans hA) (H A ((le_max_right _ _).trans hA))

end
end ColdStartV13.V0106NormalizedFinalReceiver

#assert_standard_axioms ColdStartV13.V0106NormalizedFinalReceiver.original
#assert_standard_axioms ColdStartV13.V0106NormalizedFinalReceiver.native
#print axioms ColdStartV13.V0106NormalizedFinalReceiver.native
