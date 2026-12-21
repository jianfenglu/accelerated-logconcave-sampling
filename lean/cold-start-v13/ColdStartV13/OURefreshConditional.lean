import ColdStartV13.OUEntropy
import ColdStartV13.ApproxLMCTransfer
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import ColdStartV13.OUProjection

/-! Conditional entropy dissipation for the actual momentum refresh. -/
namespace ColdStartV13.OURefreshConditional
open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.OUMarkov ColdStartV13.OUEntropy ColdStartV13.ApproxLMCTransfer ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The actual transition kernel of the second, independent noise addition. -/
def refreshKernel (t : ℝ) : Kernel E E :=
  gaussianStep (fun x : E => Real.exp (-t) • x) (1-Real.exp (-(2*t)))

instance refreshKernel_markov (t : ℝ) : IsMarkovKernel (refreshKernel (E:=E) t) :=
  gaussianStep_markov (fun x : E => Real.exp (-t) • x)
    (continuous_const.smul continuous_id).measurable _

/-- An actual kernel composition is a fresh independent OU observation. -/
theorem refreshKernel_comp_apply (κ : Kernel X E) [IsMarkovKernel κ] (t : ℝ) (x : X) :
    (refreshKernel t ∘ₖ κ) x = ouLaw (κ x) t := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Kernel.comp_apply,Measure.lintegral_bind (refreshKernel t).aemeasurable hf.aemeasurable,
    ouLaw,lintegral_map hf (by unfold ouStep; fun_prop),lintegral_prod _ (by unfold ouStep; fun_prop)]
  apply lintegral_congr
  intro z
  rw [refreshKernel,gaussianStep_apply (fun x : E => Real.exp (-t) • x) (continuous_const.smul continuous_id).measurable,
    lintegral_map hf (by fun_prop)]
  rfl

/-- The refresh keeps position and updates only momentum with a fresh
independent standard Gaussian. -/
def refreshJoint (μ : Measure X) (κ : Kernel X E) (t : ℝ) : Measure (X×E) :=
  ((μ ⊗ₘ κ).prod (stdGaussian E)).map (fun z : (X×E)×E => (z.1.1,ouStep t (z.1.2,z.2)))

/-- The joint step disintegrates over the unchanged position marginal. -/
theorem refreshJoint_eq_compProd (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X E) [IsMarkovKernel κ] (t : ℝ) :
    refreshJoint μ κ t = μ ⊗ₘ (refreshKernel t ∘ₖ κ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hO : Measurable (ouStep (H:=E) t) := by unfold ouStep; fun_prop
  have hM : Measurable (fun z : (X×E)×E => (z.1.1,ouStep t (z.1.2,z.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      (hO.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hF : Measurable (fun z : (X×E)×E => f (z.1.1,ouStep t (z.1.2,z.2))) := hf.comp hM
  rw [refreshJoint,lintegral_map hf hM,lintegral_prod _ hF.aemeasurable,
    Measure.lintegral_compProd hF.lintegral_prod_right',Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro x
  have hf' : Measurable (fun y : E => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  have hF' : Measurable (fun z : E×E => f (x,ouStep t z)) := hf'.comp hO
  rw [refreshKernel_comp_apply,ouLaw,lintegral_map hf' hO,lintegral_prod _ hF'.aemeasurable]

/-- Strong Data Processing in each retained-position fibre. The constant
matches the momentum refresh in the v13 physical step. -/
theorem conditional_kl_refresh [Nontrivial E] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X E) [IsMarkovKernel κ] {ξ : ℝ} (hξ : 0 ≤ ξ) :
    klDiv (refreshJoint μ κ (Real.log (1+ξ)/2)) (μ.prod (stdGaussian E)) ≤
      ENNReal.ofReal (1/(1+ξ)) * klDiv (μ ⊗ₘ κ) (μ.prod (stdGaussian E)) := by
  let t := Real.log (1+ξ)/2
  have hP : 0 < 1+ξ := by linarith
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hA : ENNReal.ofReal (Real.exp (-(2*t))) = ENNReal.ofReal (1/(1+ξ)) := by
    rw [show 2*t = Real.log (1+ξ) by dsimp [t]; ring,Real.exp_neg,Real.exp_log hP,one_div]
  change klDiv (refreshJoint μ κ t) _ ≤ _
  rw [refreshJoint_eq_compProd,← Measure.compProd_const,klDiv_compProd_right,
    klDiv_compProd_right,← hA]
  simp only [Kernel.const_apply,refreshKernel_comp_apply]
  have hM : Measurable (fun x => klDiv (κ x) (stdGaussian E)) :=
    Kernel.measurable_klDiv κ (Kernel.const X (stdGaussian E))
  rw [← lintegral_const_mul _ hM]
  exact lintegral_mono (fun x => ou_entropy_contraction (κ x) ht)

end
end ColdStartV13.OURefreshConditional
