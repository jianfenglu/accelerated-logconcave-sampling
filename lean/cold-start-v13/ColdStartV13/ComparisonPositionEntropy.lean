import ColdStartV13.ComparisonPhaseBounds
import ColdStartV13.HeatKLCap
import ColdStartV13.KernelEntropyMeasurable

/-! The actual fixed-history input position entropy H_X is finite and
uniformly bounded over the realized old lengths, including the seed. -/
namespace ColdStartV13.ComparisonPositionEntropy
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonPhaseBounds
open ColdStartV13.HeatKLCap ColdStartV13.KernelEntropyMeasurable
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.ComparisonPositionTail ColdStartV13.ComparisonTableTree
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonMomentStep
open ColdStartV13.ActualMeanSlope ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {p d : ℕ} {q L : ℝ}

set_option maxHeartbeats 900000 in
theorem phasePositionEntropy_uniform (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal} (hLip : LipschitzWith C (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℕ→ℝ×ℝ,
      let H := klDiv (phaseLaw F n ξ h j).fst (gibbs V)
      H ≠ ⊤ ∧ H.toReal ≤ M := by
  obtain ⟨K,hK,hUniform⟩ := phaseSecondMoment_uniform F n ξ j
  let A := ‖V 0‖+‖fderiv ℝ V 0‖+(C:ℝ)
  let a : ℝ := (1/64)^2
  let M := |Real.log (prefactor (Space d) a)|+|Real.log (partition V)|+2*A+2*A*K
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨M,by unfold M; positivity,fun h => ?_⟩
  let Λ := phaseLaw F n ξ h j
  obtain ⟨hP,hMo⟩ := phaseLaw_hasMoment F n ξ h j
  let : IsProbabilityMeasure Λ := hP
  have hMem : MemLp (id : Space d→Space d) 2 Λ.fst := by
    apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_fst.aemeasurable).2
    have hM := hasMoment_memLp_two Λ hMo
    exact hM.norm.mono' (by fun_prop) (Eventually.of_forall fun z => by
      change ‖z.1‖ ≤ ‖z‖
      exact le_max_left _ _)
  have hII : (∫ x : Space d, ‖x‖^2 ∂Λ.fst) ≤ (∫ z : Phase d, ‖z‖^2 ∂Λ) := by
    unfold Measure.fst
    rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
    have hI : Integrable (fun x : Space d => ‖x‖^2) Λ.fst := hMem.integrable_norm_pow' (p:=2)
    exact integral_mono (hI.comp_aemeasurable measurable_fst.aemeasurable)
      ((hasMoment_memLp_two Λ hMo).integrable_norm_pow' (p:=2))
      (fun z => pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
  have hShape : ∃ β : Measure (Space d), IsProbabilityMeasure β ∧ ∃ v : ℝ,
      a ≤ v ∧ Λ.fst = heatLaw β v := by
    cases j with
    | zero =>
      refine ⟨Measure.dirac 0,inferInstance,1,by unfold a; norm_num,?_⟩
      change ((stdGaussian (Space d)).prod (stdGaussian (Space d))).fst = _
      rw [standard_heat_representation,Measure.fst_prod]
    | succ j =>
      obtain ⟨β,hB,_,hEq⟩ := phaseLaw_is_heat_observation F n ξ h j
      refine ⟨β,hB,(length (h j).1 (h j).2)^2,?_ ,hEq⟩
      exact pow_le_pow_left₀ (by norm_num) (frozenLength_lower _ _) 2
  obtain ⟨β,hB,v,hv,hSh⟩ := hShape
  let : IsProbabilityMeasure β := hB
  have hD := heat_kl_le_second β (show 0<a by unfold a; norm_num) hv hV hLip hIV (hSh ▸ hMem)
  rw [← hSh] at hD
  refine ⟨hD.1,hD.2.trans ?_⟩
  change _ + 2*A*(∫ x : Space d, ‖x‖^2 ∂Λ.fst) ≤ M
  unfold M
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hII.trans (hUniform h))
    (show 0 ≤ 2*A by positivity)) _

set_option maxHeartbeats 800000 in
theorem actual_positionEntropy_integrable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal} (hLip : LipschitzWith C (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    let H := fun a : Fin j→ℝ => klDiv (historyPositionKernel F n ξ j a) (gibbs V)
    (∫⁻ a, H a ∂pastLaw j) ≠ ⊤ ∧ Integrable (fun a => (H a).toReal) (pastLaw j) := by
  intro H
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsMarkovKernel (historyPositionKernel F n ξ j) := by
    unfold historyPositionKernel
    infer_instance
  have hm : Measurable H := kernelKL_measurable (historyPositionKernel F n ξ j)
    (Kernel.const (Fin j→ℝ) (gibbs V))
  obtain ⟨M,hM,hB⟩ := phasePositionEntropy_uniform F n ξ j hV hLip hIV
  have he (h : ℕ→ℝ×ℝ) : H (pastLengths j h) = klDiv (phaseLaw F n ξ h j).fst (gibbs V) := by
    change klDiv ((pastKernel F n ξ j).fst (pastLengths j h)) (gibbs V) = _
    rw [Kernel.fst_apply,pastKernel_eq_frozenPhase]
    rfl
  have hDom : ∀ᵐ a ∂pastLaw j, H a ≤ ENNReal.ofReal M := by
    unfold pastLaw
    apply (ae_map_iff (pastLengths_measurable j).aemeasurable (measurableSet_le hm measurable_const)).2
    exact Eventually.of_forall fun h => by
      obtain ⟨hFin,hBd⟩ := hB h
      rw [he,← ENNReal.ofReal_toReal hFin]
      exact ENNReal.ofReal_le_ofReal hBd
  have hI : (∫⁻ a, H a ∂pastLaw j) ≤ ENNReal.ofReal M := by
    refine (lintegral_mono_ae hDom).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  refine ⟨ne_of_lt (hI.trans_lt ENNReal.ofReal_lt_top),?_⟩
  refine (integrable_const M).mono' hm.ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [hDom] with h hh
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hM)

end
end ColdStartV13.ComparisonPositionEntropy

