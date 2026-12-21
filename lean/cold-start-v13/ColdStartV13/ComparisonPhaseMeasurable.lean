import ColdStartV13.ComparisonEndpointDensities
import ColdStartV13.SourcePhaseFisher
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Variance/history-measurable versions of the physical comparison
phase and its genuine position score, with no optimal transport selection. -/
namespace ColdStartV13.ComparisonPhaseMeasurable
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonEndpointDensities
open ColdStartV13.HeatEquation ColdStartV13.HeatNoiseScore ColdStartV13.HeatConditionalDissipation
open ColdStartV13.ComparisonMomentStep ColdStartV13.SourcePhaseRetained ColdStartV13.SourcePhaseFisher
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.PhysicalLengthReplay ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.RandomLengthDisintegration
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
section Heat
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def parameterHeatScore (κ : Kernel A E) (v : A→ℝ) (z : A×E) : E :=
  if 0 < v z.1 then logDensityScore (κ z.1) (v z.1) z.2 else 0

set_option maxHeartbeats 800000 in
theorem parameterHeatScore_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    {v : A→ℝ} (hv : Measurable v) :
    Measurable (parameterHeatScore κ v) := by
  let η : Kernel (A×E) E := κ.comap (Prod.fst : A×E → A) (measurable_fst (β:=E))
  let W : (A×E)×E → ℝ := fun z => weight (v z.1.1) z.1.2 z.2
  have hW : Measurable W := by
    unfold W weight
    fun_prop
  have hN : StronglyMeasurable (fun z : A×E => normalizer (κ z.1) (v z.1) z.2) :=
    hW.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  have hM : StronglyMeasurable (fun z : A×E => ∫ x, weight (v z.1) z.2 x • x ∂κ z.1) := by
    have hIV : StronglyMeasurable (fun z : (A×E)×E => W z • z.2) :=
      hW.stronglyMeasurable.smul measurable_snd.stronglyMeasurable
    exact hIV.integral_kernel_prod_right' (κ:=η)
  let f : A×E→E := fun z => (v z.1)⁻¹ • ((normalizer (κ z.1) (v z.1) z.2)⁻¹ •
    (∫ x, weight (v z.1) z.2 x • x ∂κ z.1)-z.2)
  have hf : Measurable f :=
    ((hv.comp measurable_fst).inv.smul ((hN.measurable.inv.smul hM.measurable).sub measurable_snd))
  have hEq : parameterHeatScore κ v = Set.piecewise {z : A×E | 0<v z.1} f (fun _ => 0) := by
    funext z
    by_cases hz : 0 < v z.1
    · change (if 0<v z.1 then _ else _) = if 0<v z.1 then _ else _
      rw [ite_eq_left hz,ite_eq_left hz]
      dsimp [f]
      rw [logDensityScore_eq _ hz]
      congr 2
      rw [ColdStartV13.GaussianConvolution.posterior,Real.sq_sqrt hz.le,integral_tilted,← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (weight (v z.1) z.2 x/normalizer (κ z.1) (v z.1) z.2) • x =
          (normalizer (κ z.1) (v z.1) z.2)⁻¹ • (weight (v z.1) z.2 x • x)
        rw [smul_smul,div_eq_inv_mul]
    · change (if 0<v z.1 then _ else _) = if 0<v z.1 then _ else _
      rw [ite_eq_right hz,ite_eq_right hz]
  rw [hEq]
  exact hf.piecewise (measurableSet_lt measurable_const (hv.comp measurable_fst)) measurable_const

end Heat

variable {p d : ℕ} {q L : ℝ}

def parameterPhase (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j) (Phase d) :=
  parameterMap (preNoiseKernel F n ξ j ×ₖ Kernel.const (HistoryLength j) (seedLaw d))
    (fun z => physicalNoises (z.1.2/2) ξ z.2) (by unfold physicalNoises; fun_prop)

instance parameterPhase_markov (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (parameterPhase F n ξ j) := by unfold parameterPhase; infer_instance

theorem parameterPhase_apply (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (a : HistoryLength j) :
    parameterPhase F n ξ j a = noisyPhase (preNoiseKernel F n ξ j a) (a.2/2) ξ := by
  unfold parameterPhase noisyPhase
  rw [parameterMap_apply,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem historyLength_half_eq (j : ℕ) (h : ℕ→ℝ×ℝ) :
    observedLengths h j/2 = length (h j).1 (h j).2 := by unfold observedLengths length; ring

theorem parameterPhase_apply_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) :
    parameterPhase F n ξ j (pastLengths j h,observedLengths h j) = phaseLaw F n ξ h (j+1) := by
  rw [parameterPhase_apply,preNoiseKernel_apply_realized]
  change noisyPhase _ (observedLengths h j/2) ξ = _
  rw [historyLength_half_eq]
  rfl

def parameterRetained (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j) (Phase d) :=
  (preNoiseKernel F n ξ j ×ₖ Kernel.const (HistoryLength j) (stdGaussian (Space d))).map (retainMomentum ξ)

instance parameterRetained_markov (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (parameterRetained F n ξ j) := by
  unfold parameterRetained
  apply Kernel.IsMarkovKernel.map
  unfold retainMomentum
  fun_prop

theorem parameterRetained_apply (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (a : HistoryLength j) :
    parameterRetained F n ξ j a = retainedPrior (preNoiseKernel F n ξ j a) ξ := by
  unfold parameterRetained retainedPrior
  rw [Kernel.map_apply _ (by unfold retainMomentum; fun_prop),Kernel.prod_apply,Kernel.const_apply]

def parameterScore (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (V : Space d→ℝ) (z : HistoryLength j×Phase d) : Space d :=
  parameterHeatScore (parameterRetained F n ξ j).condKernel
    (fun a : HistoryLength j×Space d => (a.1.2/2)^2) ((z.1,z.2.2),z.2.1) + gradient V z.2.1

theorem parameterScore_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) : Measurable (parameterScore F n ξ j V) := by
  have hG : Measurable (gradient V) := by
    change Measurable ((toDual ℝ (Space d)).symm ∘ fderiv ℝ V)
    exact (toDual ℝ (Space d)).symm.continuous.measurable.comp
      (hV.continuous_fderiv (by norm_num)).measurable
  have hM := parameterHeatScore_measurable (parameterRetained F n ξ j).condKernel
    (v := fun a : HistoryLength j×Space d => (a.1.2/2)^2) (by fun_prop)
  exact (hM.comp (by fun_prop)).add (hG.comp (measurable_fst.comp measurable_snd))

private theorem retainedCond_congr {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {μ ν : Measure (E×E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) (x : E) :
    μ.condKernel x = ν.condKernel x := by subst ν; rfl

set_option maxHeartbeats 1200000 in
theorem parameterScore_agrees (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (V : Space d→ℝ) (a : HistoryLength j) (ha : 0 < a.2/2) :
    (fun z => parameterScore F n ξ j V (a,z)) =ᵐ[parameterPhase F n ξ j a]
      retainedPositionScore (preNoiseKernel F n ξ j a) (a.2/2) ξ V := by
  let κ := parameterRetained F n ξ j
  have he := Kernel.condKernel_apply_eq_condKernel κ a
  have hp : κ a = retainedPrior (preNoiseKernel F n ξ j a) ξ := parameterRetained_apply F n ξ j a
  have hM : (parameterPhase F n ξ j a).map Prod.snd = κ.fst a := by
    rw [parameterPhase_apply,Kernel.fst_apply,hp]
    have hJ := noisyPhase_eq_heatJoint_retained (preNoiseKernel F n ξ j a) ha.le ξ
    have hh := congrArg Measure.fst hJ
    rw [heatJoint_eq_compProd,Measure.fst_compProd] at hh
    unfold Measure.fst at hh
    rw [Measure.map_map measurable_fst measurable_swap] at hh
    exact hh
  have hP := ae_of_ae_map measurable_snd.aemeasurable (hM.symm ▸ he)
  filter_upwards [hP] with z hz
  unfold parameterScore parameterHeatScore retainedPositionScore
  rw [ite_eq_left (sq_pos_of_pos ha)]
  change logDensityScore (κ.condKernel (a,z.2)) ((a.2/2)^2) z.1 + gradient V z.1 =
    logDensityScore ((retainedPrior (preNoiseKernel F n ξ j a) ξ).condKernel z.2) ((a.2/2)^2) z.1 + gradient V z.1
  rw [hz]
  rw [retainedCond_congr hp z.2]

def parameterFisher (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (V : Space d→ℝ) (a : HistoryLength j) : ℝ :=
  ∫ z, ‖parameterScore F n ξ j V (a,z)‖^2 ∂parameterPhase F n ξ j a

theorem parameterFisher_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) :
    Measurable (parameterFisher F n ξ j V) :=
  (((parameterScore_measurable F n ξ j hV).norm.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
      (κ := parameterPhase F n ξ j)).measurable

end
end ColdStartV13.ComparisonPhaseMeasurable
