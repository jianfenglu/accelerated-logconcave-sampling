import ColdStartV13.ModerateDecoderGaussian

/-!
# Sharp joint TV penalty for both physical noises in eq. (physicalstep)
-/

namespace ColdStartV13.ModeratePhysicalTV

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.ApproxLMCTransfer ColdStartV13.TVTransfer
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

theorem gaussianJoint_first (μ : Measure X) [IsProbabilityMeasure μ] (a : X → E)
    (ha : Measurable a) (τ : ℝ) : (gaussianJoint μ a τ).fst = μ := by
  let : IsMarkovKernel (gaussianStep a τ) := gaussianStep_markov a ha τ
  rw [gaussianJoint_eq_compProd _ _ ha,Measure.fst_compProd]

def whitened (μ : Measure X) (a : X → E) (ξ : ℝ) : Measure ((X×E)×E) :=
  gaussianJoint (gaussianJoint μ a 1) (fun w => (Real.sqrt ξ)⁻¹ • a w.1) 1

theorem whitened_probability (μ : Measure X) [IsProbabilityMeasure μ] (a : X → E)
    (ha : Measurable a) (ξ : ℝ) : IsProbabilityMeasure (whitened μ a ξ) := by
  let : IsMarkovKernel (gaussianStep a 1) := gaussianStep_markov a ha 1
  let : IsMarkovKernel (gaussianStep (fun w : X×E => (Real.sqrt ξ)⁻¹ • a w.1) 1) :=
    gaussianStep_markov _ (by fun_prop) 1
  let : IsProbabilityMeasure (gaussianJoint μ a (1:ℝ)) := by
    rw [gaussianJoint_eq_compProd _ _ ha]
    infer_instance
  unfold whitened
  rw [gaussianJoint_eq_compProd _ _ (by fun_prop),gaussianJoint_eq_compProd _ _ ha]
  infer_instance

theorem whitened_joint_kl (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {ξ : ℝ} (hξ : 0 < ξ)
    (hI : Integrable (fun v => ‖a v-b v‖^2) μ) :
    klDiv (whitened μ a ξ) (whitened μ b ξ) =
      ENNReal.ofReal ((1+ξ⁻¹)*(∫ v, ‖a v-b v‖^2 ∂μ)/2) := by
  let A := gaussianJoint μ a 1
  let B := gaussianJoint μ b 1
  let c := (Real.sqrt ξ)⁻¹
  let a' := fun w : X×E => c • a w.1
  let b' := fun w : X×E => c • b w.1
  have ha' : Measurable a' := by unfold a'; fun_prop
  have hb' : Measurable b' := by unfold b'; fun_prop
  let : IsMarkovKernel (gaussianStep a 1) := gaussianStep_markov a ha 1
  let : IsMarkovKernel (gaussianStep b 1) := gaussianStep_markov b hb 1
  let : IsProbabilityMeasure A := by unfold A; rw [gaussianJoint_eq_compProd _ _ ha]; infer_instance
  let : IsProbabilityMeasure B := by unfold B; rw [gaussianJoint_eq_compProd _ _ hb]; infer_instance
  let : IsMarkovKernel (gaussianStep a' 1) := gaussianStep_markov a' ha' 1
  let : IsMarkovKernel (gaussianStep b' 1) := gaussianStep_markov b' hb' 1
  have hc : c^2 = ξ⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt hξ.le]
  have hpoint : (fun w => ‖a' w-b' w‖^2) = fun w => ξ⁻¹ * ‖a w.1-b w.1‖^2 := by
    funext w
    unfold a' b'
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hc]
  have hf := gaussianJoint_first μ a ha 1
  have hp : Integrable (fun w : X×E => ‖a w.1-b w.1‖^2) A := by
    have hm : Measurable (fun x => ‖a x-b x‖^2) := by fun_prop
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp (by
      change Integrable _ A.fst
      rwa [show A.fst=μ from hf])
  have hI' : Integrable (fun w => ‖a' w-b' w‖^2) A := by
    rw [hpoint]
    exact hp.const_mul _
  have hE : (∫ w : X×E, ‖a w.1-b w.1‖^2 ∂A) = ∫ x, ‖a x-b x‖^2 ∂μ := by
    have hm : Measurable (fun x => ‖a x-b x‖^2) := by fun_prop
    rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    change (∫ x, ‖a x-b x‖^2 ∂A.fst) = _
    rw [show A.fst=μ from hf]
  change klDiv (gaussianJoint A a' 1) (gaussianJoint B b' 1) = _
  rw [gaussianJoint_eq_compProd _ _ ha',gaussianJoint_eq_compProd _ _ hb',
    klDiv_compProd_eq_add,← gaussianJoint_eq_compProd _ _ ha',← gaussianJoint_eq_compProd _ _ hb',
    gaussianJoint_kl _ _ _ ha' hb' one_pos hI',
    show klDiv A B = _ from gaussianJoint_kl μ a b ha hb one_pos hI,
    hpoint,integral_const_mul,hE,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

def readPhysical (x : E) (b ξ : ℝ) (w : (X×E)×E) : E×E :=
  (x+b • w.1.2,(Real.sqrt ξ/Real.sqrt (1+ξ)) • w.2)

/-- Under the coupled impulses the actual noisy physical pairs differ
in event-TV by the source sharp two-noise price. -/
theorem physical_pair_tv (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {ξ : ℝ} (hξ : 0 < ξ)
    (x : E) (gain : ℝ) (hI : Integrable (fun v => ‖a v-b v‖^2) μ) :
    eventTV ((whitened μ a ξ).map (readPhysical x gain ξ))
      ((whitened μ b ξ).map (readPhysical x gain ξ)) ≤
      Real.sqrt (1+ξ⁻¹)*Real.sqrt (∫ v, ‖a v-b v‖^2 ∂μ)/2 := by
  let : IsProbabilityMeasure (whitened μ a ξ) := whitened_probability μ a ha ξ
  let : IsProbabilityMeasure (whitened μ b ξ) := whitened_probability μ b hb ξ
  have hm : Measurable (readPhysical (X:=X) x gain ξ) := by unfold readPhysical; fun_prop
  have h := whitened_joint_kl μ a b ha hb hξ hI
  have hp : 0 ≤ ∫ x, ‖a x-b x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ((eventTV_map_le _ hm _ _).trans
    (eventTV_le_sqrt_of_klDiv_le (by positivity) h.le)).trans_eq ?_
  rw [show (1+ξ⁻¹)*(∫ x, ‖a x-b x‖^2 ∂μ)/2/2 =
    (1+ξ⁻¹)*(∫ x, ‖a x-b x‖^2 ∂μ)/4 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]

end
end ColdStartV13.ModeratePhysicalTV
