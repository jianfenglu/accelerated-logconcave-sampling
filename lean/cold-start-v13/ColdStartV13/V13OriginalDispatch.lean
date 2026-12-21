import ColdStartV13.V13OriginalNormalization
import ColdStartV13.ConditionDispatch

/-!
# Original-mode dispatch, with an explicit moderate-TV premise

The top-level program computes the condition number and scale by
arithmetic/square root, uses the input gradient only, and affine-maps
the output. This is not a standalone proof of the moderate branch TV.
-/

namespace ColdStartV13.V13OriginalDispatch

open Real Set MeasureTheory InnerProductSpace
open ColdStartV13.Precision ColdStartV13.VisitController ColdStartV13.VisitArithmetic
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitVectorArithmetic
open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch ColdStartV13.FallbackChargedSearch
open ColdStartV13.V13LargeConditionFallback
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.ConditionSplitBounds ColdStartV13.ConditionDispatch
open ColdStartV13.V13OriginalNormalization ColdStartV13.GibbsCurvature
open scoped RealInnerProductSpace NNReal

noncomputable section

def originalRun {d : ℕ} (A : ℕ) (ε m L : ℝ) (p : Vec d) (g : Vec d → Vec d) (moderate : Supply d)
    (first : Vec d) (draws : List (Vec d)) : Exec (Run d) :=
  (opDiv L m).thenDo fun κ =>
    (opSqrt L).thenDo fun r =>
      (opDiv 1 r).thenDo fun c =>
        (run A ε κ (fun x => (normalizedOracleRun p c g x).value) moderate first draws).thenDo fun s =>
          (addNoiseRun p s.sample c).thenDo fun y =>
            Exec.pure ⟨y,s.queries,s.gradientAdapter+3*d*s.queries⟩

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
theorem normalizationRun_value {U : E → ℝ} (hD : Differentiable ℝ U) (p : E) (L : ℝ)
    (x : Vec Dim) :
    (normalizedOracleRun (coords p) (scale L) (coordinateOracle (gradient U)) x).value =
      coordinateOracle (gradient (normalized U p L)) x := by
  obtain ⟨y,rfl⟩ : ∃ y : E, coords y = x := ⟨fromCoords x,coords_fromCoords x⟩
  simp only [normalizedOracleRun_exact,← coords_smul,← coords_add,coordinateOracle_realized,
    normalized_gradient hD,affine]

set_option maxHeartbeats 800000 in
omit [MeasurableSpace E] [BorelSpace E] in
theorem originalRun_realized {U : E → ℝ} (hD : Differentiable ℝ U) (A : ℕ)
    (ε m L : ℝ) (p : E) (md : Supply Dim) (first : E) (l : List E) :
    let V := normalized U p L
    let s := run A ε (L/m) (coordinateOracle (gradient V)) md (coords first) (l.map coords)
    let r := originalRun A ε m L (coords p) (coordinateOracle (gradient U)) md (coords first) (l.map coords)
    r.value.sample = coords (affine p L (fromCoords s.value.sample)) ∧
      r.value.queries = s.value.queries ∧
      r.value.gradientAdapter = s.value.gradientAdapter+3*Dim*s.value.queries ∧
      r.tape.length ≤ 3+s.tape.length+2*Dim := by
  intro V s r
  have hg := funext (normalizationRun_value hD p L)
  have hsc : (√L)⁻¹ = scale L := rfl
  simp only [r,originalRun,Exec.thenDo,opDiv,opSqrt,Exec.pure,one_div,hsc,hg,addNoiseRun_exact,
    List.append_nil,List.length_append,List.length_cons,List.length_nil]
  refine ⟨?_,rfl,rfl,?_⟩
  · change coords p+scale L • s.value.sample = _
    rw [affine,coords_add,coords_smul,coords_fromCoords]
  · have h := addNoiseRun_cost_le (coords p) s.value.sample (scale L)
    change 0+1+(0+1+(0+1+(s.tape.length+(addNoiseRun (coords p) s.value.sample (scale L)).tape.length))) ≤ _
    omega

omit [MeasurableSpace E] [BorelSpace E] in
theorem originalRun_budgets {U : E → ℝ} (hD : Differentiable ℝ U) (A : ℕ)
    (hA : 16*(thresholdPower+10) ≤ A) {ε : ℝ} (hε : 0 < ε)
    {m L : ℝ} (hk : 1 ≤ L/m) (hd : 1 ≤ Dim)
    (p : E) (md : Supply Dim) (first : E) (l : List E)
    (hN : size Dim ε^thresholdPower < L/m →
      l.length = (fallbackSetup (normalized U p L) (L/m) ε).2.steps) :
    let u := size Dim ε
    let b := finalConstant A*√(L/m)*exp (finalConstant A*√(log u*log (log u)))
    let r := originalRun A ε m L (coords p) (coordinateOracle (gradient U)) md (coords first) (l.map coords)
    (r.value.queries : ℝ) ≤ b ∧
      ((r.tape.length+r.value.gradientAdapter:ℕ):ℝ) ≤ 9*(Dim:ℝ)*b := by
  intro u b r
  let V := normalized U p L
  let s := run A ε (L/m) (coordinateOracle (gradient V)) md (coords first) (l.map coords)
  let B := combinedCoefficient*allowance A u (L/m)
  have hB := main_allowance A u (L/m)
  have hB' : B ≤ b := hB
  have hC := combinedCoefficient_ge 1 (by norm_num)
  have hD0 : 0 ≤ (Dim:ℝ) := by positivity
  have hD' : 1 ≤ (Dim:ℝ) := by exact_mod_cast hd
  have hsqrt : 1 ≤ √(L/m) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hk
  have hbase : 1 ≤ allowance A u (L/m) := hsqrt.trans (sqrt_le_allowance A)
  have hB1 : 1 ≤ B := by unfold B; nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hbase)]
  have hDB : (Dim:ℝ) ≤ (Dim:ℝ)*B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB1 hD0
  obtain ⟨_,hrQ,hrA,hrT⟩ := originalRun_realized hD A ε m L p md first l
  have hrQ' : r.value.queries = s.value.queries := hrQ
  have hrs := run_both_budgets (normalized_diff hD p L) hk hε hd A hA md first l hN
  have hSQ : (s.value.queries : ℝ) ≤ B := hrs.1
  have hST : ((s.tape.length+s.value.gradientAdapter:ℕ):ℝ) ≤ (Dim:ℝ)*B :=
      hrs.2.trans_eq (by unfold B; ring)
  have hraw : ((r.tape.length+r.value.gradientAdapter:ℕ):ℝ) ≤
      3+(s.tape.length:ℝ)+2*(Dim:ℝ)+(s.value.gradientAdapter:ℝ)+3*(Dim:ℝ)*s.value.queries := by
    have h : r.tape.length+r.value.gradientAdapter ≤
        3+s.tape.length+2*Dim+s.value.gradientAdapter+3*Dim*s.value.queries := by
      rw [show r.value.gradientAdapter = s.value.gradientAdapter+3*Dim*s.value.queries from hrA]
      have ht : r.tape.length ≤ 3+s.tape.length+2*Dim := hrT
      omega
    exact_mod_cast h
  have hQ := mul_le_mul_of_nonneg_left hSQ (show 0 ≤ 3*(Dim:ℝ) by positivity)
  have hFinal := mul_le_mul_of_nonneg_left hB' (show 0 ≤ 9*(Dim:ℝ) by positivity)
  push_cast at hST
  exact ⟨(by rw [hrQ']; exact hSQ.trans hB'), by nlinarith only [hraw,hST,hDB,hQ,hFinal,hD']⟩


def affineEquiv (p : E) {L : ℝ} (hL : 0 < L) : E ≃ᵐ E where
  toFun := affine p L
  invFun := fun x => (scale L)⁻¹ • (x-p)
  left_inv := by
    intro x
    change (scale L)⁻¹ • ((p+scale L • x)-p) = x
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (scale_pos hL).ne',one_smul]
  right_inv := by
    intro x
    unfold affine
    rw [smul_smul,mul_inv_cancel₀ (scale_pos hL).ne',one_smul]
    abel
  measurable_toFun := (affine_continuous p L).measurable
  measurable_invFun :=
    ((continuous_id.sub continuous_const).const_smul _).measurable

theorem eventTV_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) :
    TVTransfer.eventTV (μ.map e) (ν.map e) = TVTransfer.eventTV μ ν := by
  unfold TVTransfer.eventTV
  rw [← sSup_range,← sSup_range]
  congr 1
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨⟨e ⁻¹' s.1,e.measurable s.2⟩,?_⟩
    simp only [measureReal_def,Measure.map_apply e.measurable s.2]
  · rintro ⟨s,rfl⟩
    refine ⟨⟨e.symm ⁻¹' s.1,e.symm.measurable s.2⟩,?_⟩
    simp only [measureReal_def,Measure.map_apply e.measurable (e.symm.measurable s.2),← preimage_comp,
      MeasurableEquiv.symm_comp_self]
    rfl


def originalLaw (U : E → ℝ) (A : ℕ) (ε m L : ℝ) (p : E) : Measure E :=
  (dispatchLaw (normalized U p L) A ε (L/m)).map (affine p L)

/-- Original parameters, mode, target, and error. The only missing lane is
the TV bound for the exact normalized moderate Gaussian driver. -/
theorem originalLaw_tv_given_moderate {U : E → ℝ} (hD : Differentiable ℝ U) (A : ℕ) {m L : ℝ≥0}
    (hm : 0 < m) (hU : StrongConvexOn univ (m:ℝ) U) (hG : LipschitzWith L (gradient U))
    (p : E) (hmode : ∀ x, U p ≤ U x) (hd : 1 ≤ Dim) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4)
    (moderateAccuracy : (L:ℝ)/m ≤ size Dim ε^thresholdPower →
      TVTransfer.eventTV (moderateLaw (normalized U p L) A ε ((L:ℝ)/m))
        (gibbs (normalized U p L)) ≤ ε) :
    TVTransfer.eventTV (originalLaw U A ε m L p) (gibbs U) ≤ ε := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmL : m ≤ L := by exact_mod_cast original_condition_ge_one hU hD hG
  have hL : 0 < L := hm.trans_le hmL
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  let κ : ℝ≥0 := L/m
  have hκ : 1 ≤ κ := (le_div_iff₀ hm).2 (by simpa only [one_mul] using hmL)
  have he : (κ:ℝ) = (L:ℝ)/m := by rfl
  have hcurv : StrongConvexOn univ (κ:ℝ)⁻¹ (normalized U p L) := by
    rw [he,inv_div]
    exact normalized_strong hU hL' p
  have ht := dispatchLaw_tv_given_moderate (normalized_diff hD p L) A hκ hcurv
    (normalized_gradient_lip hD hL hG p) (normalized_zero U p L) (normalized_nonneg hmode L) hd hε hε'
    (by rw [he]; exact moderateAccuracy)
  have hI := gibbs_integrable_of_mode hm' hU hD.continuous p hmode
  have hmap := affine_gibbs hD.continuous hI p hL'
  rw [← hmap,originalLaw,← he]
  change TVTransfer.eventTV ((dispatchLaw (normalized U p L) A ε κ).map (affineEquiv p hL'))
    ((gibbs (normalized U p L)).map (affineEquiv p hL')) ≤ _
  rw [eventTV_map_equiv]
  exact ht

end Actual
end
end ColdStartV13.V13OriginalDispatch
