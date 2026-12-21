import ColdStartV13.PastShiftedPlane
import ColdStartV13.KineticReferencePair
import ColdStartV13.ComparisonLengthContinuous

/-! Jointly measurable actual comparison laws: retain scalar past
lengths and current length, and then the auxiliary smoothing variance.
No optimal map or selector is needed to construct these data. -/
namespace ColdStartV13.ComparisonEndpointKernels
open MeasureTheory ProbabilityTheory
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.PastShiftedPlane ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitOuterArithmetic
open ColdStartV13.KineticReferencePair ColdStartV13.HeatTail
open scoped ENNReal
noncomputable section

/-- Measurable pushforward of each fibre by a map allowed to depend
on the same parameter. -/
def parameterMap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsSFiniteKernel κ] (f : A×B→C) (hf : Measurable f) : Kernel A C where
  toFun a := (κ a).map (fun b => f (a,b))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hsec (a : A) : Measurable (fun b => f (a,b)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    simp_rw [Measure.map_apply (hsec _) hs]
    exact Kernel.measurable_kernel_prodMk_left (κ:=κ) (hf hs)

theorem parameterMap_apply {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsSFiniteKernel κ] (f : A×B→C) (hf : Measurable f) (a : A) :
    parameterMap κ f hf a = (κ a).map (fun b => f (a,b)) := rfl

instance parameterMap_markov {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsMarkovKernel κ] (f : A×B→C) (hf : Measurable f) :
    IsMarkovKernel (parameterMap κ f hf) :=
  ⟨fun _a => (Measure.isProbabilityMeasure_map_iff
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance⟩

abbrev HistoryLength (j : ℕ) := (Fin j→ℝ)×ℝ
abbrev HistoryLengthVariance (j : ℕ) := HistoryLength j×ℝ

variable {p d : ℕ} {q L : ℝ}

def phaseInputKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j) (Phase d×NoiseBlock p (n+1) d) :=
  ((pastKernel F n ξ j).comap Prod.fst measurable_fst) ×ₖ
    Kernel.const (HistoryLength j) (baseLaw p (n+1) d)

instance phaseInputKernel_markov (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (phaseInputKernel F n ξ j) := by unfold phaseInputKernel; infer_instance

theorem phaseInputKernel_apply (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (a : HistoryLength j) :
    phaseInputKernel F n ξ j a = (pastKernel F n ξ j a.1).prod (baseLaw p (n+1) d) := by
  rw [phaseInputKernel,Kernel.prod_apply,Kernel.comap_apply,Kernel.const_apply]

def paramPreNoise (F : Frame p q L (Space d)) (n j : ℕ)
    (z : HistoryLength j×(Phase d×NoiseBlock p (n+1) d)) : Phase d :=
  beforeNoise (z.1.2/2) (impulseAtLength F n z.1.2) z.2

theorem paramPreNoise_measurable (F : Frame p q L (Space d)) (n j : ℕ) :
    Measurable (paramPreNoise F n j) := by
  have hs : Measurable (fun z : HistoryLength j×(Phase d×NoiseBlock p (n+1) d) => z.1.2) :=
    measurable_snd.comp measurable_fst
  have hW := (impulseAtLength_continuous F n).measurable.comp (hs.prodMk measurable_snd)
  exact ((measurable_fst.comp (measurable_fst.comp measurable_snd)).add
      ((hs.div_const 2).smul hW)).prodMk hW

def preNoiseKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j) (Phase d) :=
  parameterMap (phaseInputKernel F n ξ j) (paramPreNoise F n j) (paramPreNoise_measurable F n j)

instance preNoiseKernel_markov (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (preNoiseKernel F n ξ j) := by unfold preNoiseKernel; infer_instance

theorem preNoiseKernel_apply_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) :
    preNoiseKernel F n ξ j (pastLengths j h,observedLengths h j) =
      beforeNoiseLaw (phaseLaw F n ξ h j) (baseLaw p (n+1) d)
        (length (h j).1 (h j).2) (frozenImpulse F n (h j).1 (h j).2) := by
  unfold preNoiseKernel beforeNoiseLaw
  rw [parameterMap_apply,phaseInputKernel_apply,pastKernel_eq_frozenPhase]
  congr 1
  funext z
  unfold paramPreNoise observedLengths
  rw [show sampleLength (1/16) (h j).1 (h j).2 / 2 = length (h j).1 (h j).2 by unfold length; ring]
  exact congrArg (beforeNoise (length (h j).1 (h j).2) · z)
    (funext (impulseAtLength_actual F n (h j).1 (h j).2))

def pairAtHistory (j : ℕ) (z : HistoryLengthVariance j×(Phase d×Space d)) : Phase d :=
  let b := z.1.1.2/2
  let u := z.1.2
  let Z := z.2.1.1 + Real.sqrt (u+b^2) • z.2.2
  (Z,Z-b • z.2.1.2)

theorem pairAtHistory_measurable (j : ℕ) : Measurable (pairAtHistory (d:=d) j) := by
  unfold pairAtHistory
  fun_prop

/-- (Z,B), with the same Gaussian in both endpoints and their actual
positions recovered from the pre-noise current momentum. -/
def comparisonEndpointKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLengthVariance j) (Phase d) :=
  parameterMap (((preNoiseKernel F n ξ j).comap Prod.fst measurable_fst) ×ₖ
      Kernel.const (HistoryLengthVariance j) (stdGaussian (Space d)))
    (pairAtHistory j) (pairAtHistory_measurable j)

instance comparisonEndpointKernel_markov (F : Frame p q L (Space d))
    (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (comparisonEndpointKernel F n ξ j) := by unfold comparisonEndpointKernel; infer_instance

theorem comparisonEndpointKernel_apply (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (a : HistoryLengthVariance j) :
    comparisonEndpointKernel F n ξ j a =
      endpointLaw (preNoiseKernel F n ξ j a.1) (a.1.2/2) a.2 := by
  unfold comparisonEndpointKernel endpointLaw
  rw [parameterMap_apply,Kernel.prod_apply,Kernel.comap_apply,Kernel.const_apply]
  rfl

theorem comparisonEndpointKernel_apply_realized (F : Frame p q L (Space d))
    (n : ℕ) (ξ : ℝ) (j : ℕ) (h : ℕ→ℝ×ℝ) {u : ℝ} (hu : 0 ≤ u) :
    comparisonEndpointKernel F n ξ j ((pastLengths j h,observedLengths h j),u) =
      physicalEndpointLaw (beforeNoiseLaw (phaseLaw F n ξ h j) (baseLaw p (n+1) d)
        (length (h j).1 (h j).2) (frozenImpulse F n (h j).1 (h j).2))
        (length (h j).1 (h j).2) u := by
  rw [comparisonEndpointKernel_apply,preNoiseKernel_apply_realized]
  let : IsProbabilityMeasure (phaseLaw F n ξ h j) := (phaseLaw_hasMoment F n ξ h j).1
  obtain ⟨_,hI⟩ := ColdStartV13.ComparisonPhysicalDraws.frozenImpulse_lipschitz F n (h j).1 (h j).2
  let : IsProbabilityMeasure (beforeNoiseLaw (phaseLaw F n ξ h j) (baseLaw p (n+1) d)
      (length (h j).1 (h j).2) (frozenImpulse F n (h j).1 (h j).2)) :=
    beforeNoiseLaw_probability _ _ _ hI
  have hb : observedLengths h j / 2 = length (h j).1 (h j).2 := by unfold observedLengths length; ring
  rw [hb]
  exact (physicalEndpointLaw_eq _ (length_pos _ _).le hu).symm

def historyPositionKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (Fin j→ℝ) (Space d) := (pastKernel F n ξ j).fst

theorem historyPositionKernel_apply (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : Fin j→ℝ) :
    historyPositionKernel F n ξ j h = pastPosition F n ξ j h := Kernel.fst_apply _ _

section Heat
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def heatParameterKernel (κ : Kernel A E) [IsMarkovKernel κ] (t : A→ℝ) (ht : Measurable t) :
    Kernel A E :=
  parameterMap (κ ×ₖ Kernel.const A (stdGaussian E))
    (fun z : A×(E×E) => z.2.1+Real.sqrt (t z.1) • z.2.2)
    ((measurable_fst.comp measurable_snd).add
      ((Real.continuous_sqrt.measurable.comp (ht.comp measurable_fst)).smul
        (measurable_snd.comp measurable_snd)))

instance heatParameterKernel_markov (κ : Kernel A E) [IsMarkovKernel κ] (t : A→ℝ) (ht : Measurable t) :
    IsMarkovKernel (heatParameterKernel κ t ht) := by unfold heatParameterKernel; infer_instance

theorem heatParameterKernel_apply (κ : Kernel A E) [IsMarkovKernel κ] (t : A→ℝ)
    (ht : Measurable t) (a : A) : heatParameterKernel κ t ht a = heatLaw (κ a) (t a) := by
  unfold heatParameterKernel heatLaw
  rw [parameterMap_apply,Kernel.prod_apply,Kernel.const_apply]

end Heat
end
end ColdStartV13.ComparisonEndpointKernels
