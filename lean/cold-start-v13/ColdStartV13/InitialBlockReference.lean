import ColdStartV13.EntropyJacobian
import ColdStartV13.ExactLMCMixing
import ColdStartV13.ObservationDerivatives

/-! Initial source reference observation at c=1/2. Its reference
potential and score are exact, without replacing the conditioned
density by a Gaussian or dropping the posterior score. -/
namespace ColdStartV13.InitialBlockReference
open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set ContinuousLinearMap
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianPosterior
open ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature
open ColdStartV13.EntropyJacobian ColdStartV13.ObservationDerivatives
open scoped ENNReal MeasureTheory ProbabilityTheory ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

open Lean Elab Term Meta in
local elab "initial_ref_atom%" nm:ident : term => do
  let mod := `ColdStartV13.ObservationDerivatives
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

def initialRefPotential (π : Measure E) (x z : E) : ℝ :=
  (1/2:ℝ)*‖z‖^2+smoothedPotential π (Real.sqrt (3/4)) (x+(1/2:ℝ) • z)

def initialRefObservation (π : Measure E) (x : E) : Measure E :=
  (linearObservationJoint π x 1 (1/2) (Real.sqrt (3/4))).fst

omit [CompleteSpace E] in
theorem initialRefPotential_contDiff (π : Measure E) [IsProbabilityMeasure π] (x : E) :
    ContDiff ℝ 2 (initialRefPotential π x) := by
  unfold initialRefPotential
  have hG : ContDiff ℝ 2 (fun z : E => ‖z‖^2) :=
    contDiff_norm_sq ℝ
  exact ((contDiff_const : ContDiff ℝ 2 (fun _ : E => (1/2:ℝ))).mul hG).add
    ((smoothedPotential_contDiff π (Real.sqrt_pos.mpr (by norm_num))).comp
      (contDiff_const.add (contDiff_id.const_smul _)))

omit [CompleteSpace E] in
set_option maxHeartbeats 900000 in
theorem initialRefObservation_gibbs (π : Measure E) [IsProbabilityMeasure π] (x : E) :
    let V := initialRefPotential π x
    Integrable (fun z => Real.exp (-V z)) volume ∧
      initialRefObservation π x = gibbs V := by
  intro V
  let r := Real.sqrt (3/4:ℝ)
  let U : E→ℝ := ColdStartV13.ExactLMCMixing.quadratic 1
  let d := densityValue π 1 x
  let C := (partition U*d)⁻¹
  have hd : 0 < d := (initial_ref_atom% densityValue_pos) π one_pos x
  have hPrep : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hObs0 : initialRefObservation π x =
      (stdGaussian E).withDensity (likelihoodRatio π x 1 (1/2) r) :=
    linearObservation_marginal π x (1/2) one_pos hPrep (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  let ν := initialRefObservation π x
  let : IsProbabilityMeasure ν := by
    let : IsMarkovKernel (posteriorKernel π 1) := posteriorKernel_markov π one_pos
    let : IsProbabilityMeasure (posterior π 1 x) := by
      rw [← posteriorKernel_apply]
      infer_instance
    have hJ : IsProbabilityMeasure (linearObservationJoint π x 1 (1/2) r) :=
      (Measure.isProbabilityMeasure_map_iff (by unfold GaussianObservation.channelMean; fun_prop)).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hJ
  have hIU : Integrable (fun z => Real.exp (-U z)) volume :=
    ColdStartV13.ExactLMCMixing.quadratic_integrable one_pos
  have hU : Continuous U := by unfold U ColdStartV13.ExactLMCMixing.quadratic; fun_prop
  have hZ := partition_pos hU hIU
  have hC : 0 < C := inv_pos.mpr (mul_pos hZ hd)
  have hΓ : stdGaussian E = gibbs U := ColdStartV13.ExactLMCMixing.gaussian_eq_gibbs_quadratic
  have hLikeE : likelihoodRatio π x 1 (1/2) r = fun z =>
      ENNReal.ofReal (Real.exp (-smoothedPotential π r (x+(1/2:ℝ) • z))/d) := by
    funext z
    change ENNReal.ofReal (densityValue π (1*r) (shiftedCenter x 1 (1/2) z)/d) = _
    rw [one_mul]
    unfold shiftedCenter
    rw [one_mul,(initial_ref_atom% smoothedPotential_eq_log_value) π hPrep,
      neg_neg,Real.exp_log ((initial_ref_atom% densityValue_pos) π hPrep _)]
  have hG_meas : Measurable (fun z : E => ENNReal.ofReal (Real.exp (-smoothedPotential π r (x+(1/2:ℝ) • z))/d)) :=
    ((((smoothedPotential_contDiff π hPrep).continuous.comp (by fun_prop)).neg.rexp.div_const d).measurable).ennreal_ofReal
  have hν : ν = (volume : Measure E).withDensity (fun z => ENNReal.ofReal (C*Real.exp (-V z))) := by
    change initialRefObservation π x = _
    have hU_m : Measurable (fun z : E => ENNReal.ofReal (normalizedDensity U z)) :=
      (hU.neg.rexp.div_const (partition U)).measurable.ennreal_ofReal
    rw [hObs0,hΓ,hLikeE,gibbs_eq_withDensity,← withDensity_mul _ hU_m hG_meas]
    congr 1
    funext z
    change ENNReal.ofReal (Real.exp (-U z)/partition U) *
      ENNReal.ofReal (Real.exp (-smoothedPotential π r (x+(1/2:ℝ) • z))/d) = _
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hZ.le)]
    congr 1
    have hU0 : U z = (1/2:ℝ)*‖z‖^2 := by unfold U ColdStartV13.ExactLMCMixing.quadratic; ring
    unfold V initialRefPotential
    change _ = C*Real.exp (-((1/2:ℝ)*‖z‖^2+smoothedPotential π r (x+(1/2:ℝ) • z)))
    rw [neg_add,Real.exp_add,← hU0]
    unfold C
    ring
  have hCmass : ∫⁻ z : E, ENNReal.ofReal (C*Real.exp (-V z)) ∂volume = 1 := by
    have h := measure_univ (μ:=ν)
    rwa [hν,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
  have hV := initialRefPotential_contDiff π x
  have hCV : Integrable (fun z => C*Real.exp (-V z)) (volume : Measure E) := by
    have hM : AEStronglyMeasurable (fun z => C*Real.exp (-V z)) (volume : Measure E) :=
      (continuous_const.mul hV.continuous.neg.rexp).aestronglyMeasurable
    exact (lintegral_ofReal_ne_top_iff_integrable hM (Eventually.of_forall (fun _ => by positivity))).1
      (hCmass ▸ ENNReal.one_ne_top)
  have hInt : Integrable (fun z => Real.exp (-V z)) (volume : Measure E) := by
    refine (hCV.const_mul C⁻¹).congr (Eventually.of_forall fun z => ?_)
    change C⁻¹*(C*Real.exp (-V z)) = _
    rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  have hPart : C*partition V = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hCV
      (Eventually.of_forall fun _ => by positivity),integral_const_mul] at hCmass
    exact (ENNReal.ofReal_eq_ofReal_iff (by unfold partition; positivity) zero_le_one).mp
      (by rw [ENNReal.ofReal_one]; exact hCmass)
  refine ⟨hInt,?_⟩
  change ν = gibbs V
  rw [hν,gibbs_eq_withDensity]
  have hEq : C = (partition V)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (partition_pos hV.continuous hInt).ne').2 hPart
  congr 1
  funext z
  unfold normalizedDensity
  rw [hEq,div_eq_mul_inv,mul_comm]

theorem initialRef_logGradient (π : Measure E) [IsProbabilityMeasure π] (x z : E) :
    HasGradientAt (fun z => Real.log (normalizedDensity (initialRefPotential π x) z))
      (-z-(1/2:ℝ) • gradient (smoothedPotential π (Real.sqrt (3/4))) (x+(1/2:ℝ) • z)) z := by
  let U := smoothedPotential π (Real.sqrt (3/4))
  let y := x+(1/2:ℝ) • z
  have h0 := ((smoothedPotential_contDiff π (Real.sqrt_pos.mpr (by norm_num : 0<(3/4:ℝ)))).differentiable
    (by norm_num) y).hasGradientAt.hasFDerivAt
  have hA : HasFDerivAt (fun v : E => x+(1/2:ℝ) • v) ((1/2:ℝ) • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul (1/2:ℝ)).const_add x
  have hh := h0.comp z hA
  have hq : HasFDerivAt (fun z : E => (1/2:ℝ)*‖z‖^2) (innerSL ℝ z) z := by
    convert (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1/2:ℝ) using 1
    ext v
    simp only [smul_apply,smul_eq_mul]
    ring
  have hComp : ((toDual ℝ E) (gradient U y)).comp ((1/2:ℝ) • ContinuousLinearMap.id ℝ E) =
      (1/2:ℝ) • innerSL ℝ (gradient U y) := by
    ext v
    simp only [comp_apply,smul_apply,id_apply,toDual_apply_apply,innerSL_apply_apply,
      inner_smul_right,smul_eq_mul]
  have hp : HasFDerivAt (initialRefPotential π x)
      (innerSL ℝ z+(1/2:ℝ) • innerSL ℝ (gradient U y)) z := by
    rw [← hComp]
    exact hq.add hh
  rw [hasGradientAt_iff_hasFDerivAt]
  have hV := initialRefPotential_contDiff π x
  have hIV := (initialRefObservation_gibbs π x).1
  simp_rw [log_normalizedDensity hV.continuous hIV]
  convert hp.neg.sub_const (Real.log (partition (initialRefPotential π x))) using 1
  ext v
  simp only [neg_apply,add_apply,
    smul_apply,smul_eq_mul,toDual_apply_apply,innerSL_apply_apply,inner_sub_left,
    inner_neg_left,inner_smul_left,RCLike.conj_to_real]
  ring

end
end ColdStartV13.InitialBlockReference

