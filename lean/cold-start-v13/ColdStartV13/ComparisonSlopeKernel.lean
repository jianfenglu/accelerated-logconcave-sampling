import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ComparisonEndpointKernels
import ColdStartV13.ActualMeanSlope
import ColdStartV13.SourcePlaneMomentUse
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! The mean force itself is a jointly measurable conditional
regression of a single parameterized kernel across past lengths
and current length (not an uncoordinated choice of pointwise RCDs). -/
namespace ColdStartV13.ComparisonSlopeKernel
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ActualMeanSlope
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.PastShiftedPlane ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning ColdStartV13.VisitOuterArithmetic
open ColdStartV13.SourcePlaneIntegrability ColdStartV13.SourcePlaneMomentUse
open ColdStartV13.EntropyJacobian ColdStartV13.SourceShiftedPlane ColdStartV13.GibbsCurvature
open ColdStartV13.ScoreAlgebra ColdStartV13.GibbsMode
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ}

/-- Extend the actual scaled defect through zero length by cancelling
the exact factor b algebraically before taking the conditional mean. -/
def slopeAtHistory (F : Frame p q L (Space d)) (n j : ℕ)
    (z : HistoryLength j×(Phase d×NoiseBlock p (n+1) d)) : Space d×Space d :=
  (z.2.1.1,rawRead F n (projectedAt z.1.2 z.2))

set_option maxHeartbeats 1500000 in
theorem slopeAtHistory_measurable (F : Frame p q L (Space d)) (n j : ℕ) :
    Measurable (slopeAtHistory F n j) := by
  obtain ⟨_,hR⟩ := rawRead_lipschitz F n
  exact (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
    ((hR.continuous.comp projectedAt_continuous).measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem slopeAtHistory_realized (F : Frame p q L (Space d)) (n j : ℕ) (h : ℕ→ℝ×ℝ)
    (z : Phase d×NoiseBlock p (n+1) d) :
    slopeAtHistory F n j ((pastLengths j h,observedLengths h j),z) =
      slopeGraph F n (h j).1 (h j).2 z := by
  unfold slopeAtHistory slopeGraph
  congr 1
  have hb : observedLengths h j/2 = length (h j).1 (h j).2 := by unfold observedLengths length; ring
  have hi : impulseAtLength F n (observedLengths h j) z = frozenImpulse F n (h j).1 (h j).2 z :=
    impulseAtLength_actual F n (h j).1 (h j).2 z
  rw [← hi,impulseAtLength,hb,sub_sub_cancel,smul_smul,inv_mul_cancel₀ (length_pos _ _).ne',one_smul]

def historySlopeKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j) (Space d×Space d) :=
  parameterMap (phaseInputKernel F n ξ j) (slopeAtHistory F n j) (slopeAtHistory_measurable F n j)

instance historySlopeKernel_markov (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (historySlopeKernel F n ξ j) := by unfold historySlopeKernel; infer_instance

theorem historySlopeKernel_apply_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) :
    historySlopeKernel F n ξ j (pastLengths j h,observedLengths h j) = slopeJoint F n ξ h j := by
  rw [historySlopeKernel,parameterMap_apply,phaseInputKernel_apply,pastKernel_eq_frozenPhase]
  exact congrArg (Measure.map · _) (funext (slopeAtHistory_realized F n j h))

theorem historySlopeKernel_fst (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (a : HistoryLength j) :
    (historySlopeKernel F n ξ j).fst a = pastPosition F n ξ j a.1 := by
  rw [Kernel.fst_apply,historySlopeKernel,parameterMap_apply,phaseInputKernel_apply]
  unfold pastPosition
  have hM : Measurable (fun z => slopeAtHistory F n j (a,z)) :=
    (slopeAtHistory_measurable F n j).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_fst hM]
  change ((pastKernel F n ξ j a.1).prod (baseLaw p (n+1) d)).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

def historyMeanSlope (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : HistoryLength j×Space d) : Space d :=
  ∫ g, g ∂(Kernel.condKernel (historySlopeKernel F n ξ j) z)

theorem historyMeanSlope_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (historyMeanSlope F n ξ j) :=
  (continuous_id.stronglyMeasurable.integral_kernel
    (κ:=Kernel.condKernel (historySlopeKernel F n ξ j))).measurable

private theorem condKernel_congr {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ ν : Measure (E×E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) (x : E) :
    μ.condKernel x = ν.condKernel x := by subst ν; rfl

theorem historyMeanSlope_eq_realized_ae (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) :
    (fun x => historyMeanSlope F n ξ j ((pastLengths j h,observedLengths h j),x))
      =ᵐ[pastPosition F n ξ j (pastLengths j h)] meanSlope F n ξ h j := by
  let κ := historySlopeKernel F n ξ j
  let a : HistoryLength j := (pastLengths j h,observedLengths h j)
  have he := Kernel.condKernel_apply_eq_condKernel κ a
  have hf : κ.fst a = pastPosition F n ξ j (pastLengths j h) := historySlopeKernel_fst F n ξ j a
  have hJ : κ a = slopeJoint F n ξ h j := historySlopeKernel_apply_realized F n ξ j h
  rw [hf] at he
  filter_upwards [he] with x hx
  change (∫ g, g ∂κ.condKernel (a,x)) = ∫ g, g ∂(slopeJoint F n ξ h j).condKernel x
  exact congrArg (fun m : Measure (Space d) => ∫ g, g ∂m) (hx.trans (condKernel_congr hJ x))

theorem historyMeanSlope_memLp_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) :
    MemLp (fun x => historyMeanSlope F n ξ j ((pastLengths j h,observedLengths h j),x)) 2
      (pastPosition F n ξ j (pastLengths j h)) :=
  (memLp_congr_ae (historyMeanSlope_eq_realized_ae F n ξ j h)).2 (meanSlope_memLp F n ξ h j)

theorem forceGap_joint_continuous {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V) (ξ : ℝ) :
    Continuous (fun z : Space d×Space d => forceGap V z.1 (gradient V z.1) z.2 ξ) := by
  have hC := conjugate_continuous_of_finite (finite_conjugate_of_strong_convex hm hV.continuous hSC)
  have hG : Continuous (gradient V) :=
    (toDual ℝ (Space d)).symm.continuous.comp (hV.continuous_fderiv (by norm_num))
  have hx : Continuous (fun z : Space d×Space d => V z.1) := hV.continuous.comp continuous_fst
  have hg : Continuous (fun z : Space d×Space d => ShiftedPlaneAlgebra.conjugate V z.2) := hC.comp continuous_snd
  have hi : Continuous (fun z : Space d×Space d => inner ℝ z.2 z.1) :=
    continuous_snd.inner continuous_fst
  have hn : Continuous (fun z : Space d×Space d => ‖z.2-gradient V z.1‖^2/(2*ξ)) :=
    ((continuous_snd.sub (hG.comp continuous_fst)).norm.pow 2).div_const _
  exact (hx.add hg |>.sub hi).add hn

def historyForceGap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (V : Space d→ℝ) (z : HistoryLength j×Space d) : ℝ :=
  forceGap V z.2 (gradient V z.2) (historyMeanSlope F n ξ j z) ξ

theorem historyForceGap_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V) :
    Measurable (historyForceGap F n ξ j V) :=
  (forceGap_joint_continuous hV hm hSC ξ).measurable.comp
    (measurable_snd.prodMk (historyMeanSlope_measurable F n ξ j))

theorem historyForceGap_integrable_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (h : ℕ→ℝ×ℝ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ}
    {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    Integrable (fun x => historyForceGap F n ξ j V ((pastLengths j h,observedLengths h j),x))
      (pastPosition F n ξ j (pastLengths j h)) := by
  obtain ⟨U,hU,hIU,hUeq,hTail⟩ := pastPosition_gibbs F n ξ j h
  have hM := historyMeanSlope_memLp_realized F n ξ j h
  exact hUeq ▸ forceGap_integrable hU hIU hTail hV hm hSC hLip (hUeq.symm ▸ hM) ξ

/-- All transport-side averaging can use this single measurable
conditional force-gap expectation, including for varying u. -/
theorem measurable_integral_historyForceGap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V) :
    Measurable (fun a : HistoryLength j => ∫ x, historyForceGap F n ξ j V (a,x)
      ∂((historySlopeKernel F n ξ j).fst a)) :=
  ((historyForceGap_measurable F n ξ j hV hm hSC).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=(historySlopeKernel F n ξ j).fst)).measurable

end
end ColdStartV13.ComparisonSlopeKernel

#assert_standard_axioms ColdStartV13.ComparisonSlopeKernel.historySlopeKernel_apply_realized
#print axioms ColdStartV13.ComparisonSlopeKernel.historySlopeKernel_apply_realized
#assert_standard_axioms ColdStartV13.ComparisonSlopeKernel.measurable_integral_historyForceGap
#print axioms ColdStartV13.ComparisonSlopeKernel.measurable_integral_historyForceGap
