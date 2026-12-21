import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.KineticSourceHistorySupport
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.ComparisonMixedMoment
import ColdStartV13.ComparisonPhaseMeasurable

/-! Physical averaged observables are functions of the scalar prefix
and its single appended length. -/
namespace ColdStartV13.KineticSourceHistoryParam
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.KineticLengthHistoryLaw ColdStartV13.ComparisonMixedMoment
open ColdStartV13.KineticSourceClockSelector
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonSlopeKernel
open ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.ActualMeanSlope ColdStartV13.SourceShiftedPlane ColdStartV13.SourcePlaneIntegrability
open ColdStartV13.ShiftedPlaneAlgebra ColdStartV13.ScoreAlgebra
open scoped MeasureTheory ProbabilityTheory NNReal
noncomputable section

theorem appendScalar_eq_pastLengths_succ (j : ℕ) (h : ℕ→ℝ×ℝ) :
    appendScalar j (lengthParameters j h) = pastLengths (j+1) h := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [appendScalar,lengthParameters,pastLengths]
  | cast i => simp [appendScalar,lengthParameters,pastLengths]

/-- The parameter law already used by the physical comparison kernels
is exactly the past scalar law times a fresh actual scalar. -/
theorem lengthParametersLaw_product (j : ℕ) :
    lengthParametersLaw j = (pastLaw j).prod lengthScalarLaw := by
  let R := fun h : Fin (j+1)→ℝ => ((fun i : Fin j => h i.castSucc),h (Fin.last j))
  have hR : Measurable R := (splitLength_measurePreserving j).measurable
  have hE : lengthParameters j = R ∘ pastLengths (j+1) := rfl
  unfold lengthParametersLaw
  rw [hE,← Measure.map_map hR (pastLengths_measurable (j+1))]
  exact (splitLength_measurePreserving j).map_eq

theorem fresh_scalar_supported : ∀ᵐ s ∂lengthScalarLaw, s ∈ Ico (1/32 : ℝ) (1/16) := by
  have hm : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by unfold sampleLength; fun_prop
  exact (ae_map_iff hm.aemeasurable measurableSet_Ico).mpr
    (Eventually.of_forall fun z => sampleLength_mem_Ico z.1 z.2)

/-- Every point on the genuine scalar support can be inserted as the
fresh length without changing any prior scalar history. No measurable
selection of realizing Gaussian pairs is needed. -/
theorem exists_realized_fresh_scalar (j : ℕ) (h : ℕ→ℝ×ℝ) {s : ℝ}
    (hs : s ∈ Ico (1/32 : ℝ) (1/16)) :
    ∃ h' : ℕ→ℝ×ℝ, pastLengths j h' = pastLengths j h ∧ observedLengths h' j = s := by
  classical
  obtain ⟨g,hg⟩ := exists_sampleLength_eq hs
  let h' := Function.update h j g
  refine ⟨h',?_,?_⟩
  · funext i
    change sampleLength (1/16) (h' i).1 (h' i).2 = sampleLength (1/16) (h i).1 (h i).2
    rw [show h' i = h i from Function.update_of_ne (ne_of_lt i.isLt) g h]
  · change sampleLength (1/16) (h' j).1 (h' j).2 = s
    rw [show h' j = g from Function.update_self j g h]
    exact hg

variable {p d : ℕ} {q L : ℝ}

/-- The source phase measured after a fresh sample is its next-history
kernel, exactly (not just equality of the position marginal). -/
theorem fresh_parameterPhase_eq_append (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (h : ℕ→ℝ×ℝ) :
    parameterPhase F n ξ j (lengthParameters j h) =
      pastKernel F n ξ (j+1) (appendScalar j (lengthParameters j h)) := by
  rw [appendScalar_eq_pastLengths_succ,pastKernel_eq_frozenPhase]
  exact parameterPhase_apply_realized F n ξ j h

def historyMeanGap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (V : Space d→ℝ) (a : HistoryLength j) : ℝ :=
  ∫ x, historyForceGap F n ξ j V (a,x) ∂((historySlopeKernel F n ξ j).fst a)

theorem historyMeanGap_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (V : Space d→ℝ) (h : ℕ→ℝ×ℝ) :
    historyMeanGap F n ξ j V (lengthParameters j h) =
      ∫ x, forceGap V x (gradient V x) (meanSlope F n ξ h j x) ξ ∂(phaseLaw F n ξ h j).fst := by
  let a := lengthParameters j h
  have hM := historySlopeKernel_fst F n ξ j a
  change (historySlopeKernel F n ξ j).fst a = (pastKernel F n ξ j (pastLengths j h)).fst at hM
  rw [pastKernel_eq_frozenPhase] at hM
  unfold historyMeanGap
  rw [hM]
  apply integral_congr_ae
  have he := historyMeanSlope_eq_realized_ae F n ξ j h
  change (fun x => historyMeanSlope F n ξ j (a,x)) =ᵐ[(pastKernel F n ξ j (pastLengths j h)).fst]
      meanSlope F n ξ h j at he
  rw [pastKernel_eq_frozenPhase] at he
  filter_upwards [he] with x hx
  exact congrArg (fun g => forceGap V x (gradient V x) g ξ) hx

theorem historyMeanGap_nonnegative (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (hξ : 0 ≤ ξ) {V : Space d→ℝ} (hV : Continuous V)
    {m : ℝ} (hm : 0 < m) (hSC : StrongConvexOn univ m V) (a : HistoryLength j) :
    0 ≤ historyMeanGap F n ξ j V a := by
  unfold historyMeanGap
  apply integral_nonneg
  intro x
  let g := historyMeanSlope F n ξ j (a,x)
  have hG := conjugate_support (finite_conjugate_of_strong_convex hm hV hSC g) x
  change 0 ≤ V x+conjugate V g-inner ℝ g x+‖g-gradient V x‖^2/(2*ξ)
  linarith only [hG,show 0 ≤ ‖g-gradient V x‖^2/(2*ξ) by positivity]

/-- No extra L¹ hypothesis on the mean-force gap remains for almost every
actual past scalar history. -/
theorem historyMeanGap_integrable_fresh (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ} {C : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    Integrable (historyMeanGap F n ξ j V) (lengthParametersLaw j) ∧
      ∀ᵐ h ∂pastLaw j, Integrable (fun s => historyMeanGap F n ξ j V (h,s)) lengthScalarLaw := by
  have hI := actual_mixed_forceGap_integrable F n ξ j hV hm hSC hLip
  have hN := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI).2
  have hM : Measurable (historyMeanGap F n ξ j V) :=
    measurable_integral_historyForceGap F n ξ j hV hm hSC
  have hMean : Integrable (historyMeanGap F n ξ j V) (lengthParametersLaw j) := by
    refine hN.mono' hM.aestronglyMeasurable ?_
    exact Eventually.of_forall fun a => norm_integral_le_integral_norm _
  refine ⟨hMean,?_⟩
  rw [lengthParametersLaw_product] at hMean
  exact ((integrable_prod_iff hMean.aestronglyMeasurable).1 hMean).1

end
end ColdStartV13.KineticSourceHistoryParam

#print axioms ColdStartV13.KineticSourceHistoryParam.lengthParametersLaw_product
#print axioms ColdStartV13.KineticSourceHistoryParam.historyMeanGap_integrable_fresh

#assert_standard_axioms ColdStartV13.KineticSourceHistoryParam.lengthParametersLaw_product
#assert_standard_axioms ColdStartV13.KineticSourceHistoryParam.historyMeanGap_integrable_fresh
