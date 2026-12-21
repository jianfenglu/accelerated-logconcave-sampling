import ColdStartV13.GaussianObservation
import Mathlib.Probability.Kernel.Composition.MeasureComp

namespace ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath
open ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open ColdStartV13.GaussianConvolution (posterior)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

/-- The original exact output center after a scalar observation. -/
def fromPrior (p : Measure E) (x : E) (r g s : ℝ) : Measure E :=
  ((linearObservationJoint p x r g s).fst).map (shiftedCenter x r g)

theorem law (p : Measure E) (x : E) (r g s : ℝ) (hr : 0<r) :
    fromPrior p x r g s=
      ((posterior p r x).prod γ).map (fun u : E×E=>
        (1-g^2) • x+g^2 • u.1+(r*g*s) • u.2) := by
  unfold fromPrior linearObservationJoint Measure.fst
  have hA : Measurable (shiftedCenter x r g) := by unfold shiftedCenter;fun_prop
  have hJ : Measurable (fun u : E×E=>(channelMean x r g u.1+s • u.2,u.1)) := by
    unfold channelMean
    fun_prop
  rw [Measure.map_map measurable_fst hJ,Measure.map_map hA (measurable_fst.comp hJ)]
  congr 1
  funext u
  have he : (r*g)*(g/r)=g^2 := by field_simp [hr.ne']
  simp only [Function.comp_apply,shiftedCenter,channelMean,smul_add,smul_smul,he,
    smul_sub,sub_smul,one_smul]
  abel

/-- Exact posterior mixing at one native path step. No transport
bound or chosen coupling enters this identity. -/
theorem single (p : Measure E) [IsProbabilityMeasure p] (x : E)
    {r g : ℝ} (hr : 0<r) (hg : |g|<1) :
    let s:=Real.sqrt (1-g^2)
    posteriorKernel p (r*s) ∘ₘ fromPrior p x r g s=posterior p r x := by
  intro s
  let ν := (linearObservationJoint p x r g s).fst
  have e := GaussianObservation.scalarGain_disintegrates p x hr hg
  have hσ : 0<s := by
    apply Real.sqrt_pos.2
    have h := abs_lt.mp hg
    nlinarith [mul_pos (show 0<1-g by linarith) (show 0<1+g by linarith)]
  let : IsMarkovKernel (shiftedPosteriorKernel p x r g s) := shiftedPosteriorKernel_markov p x g hr hσ
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  let : IsProbabilityMeasure (posterior p r x) := by
    rw [←posteriorKernel_apply]
    infer_instance
  have hJointMap : Measurable (fun u : E×E=>(channelMean x r g u.1+s • u.2,u.1)) := by
    unfold channelMean
    fun_prop
  let : IsProbabilityMeasure (linearObservationJoint p x r g s) :=
    (Measure.isProbabilityMeasure_map_iff hJointMap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (linearObservationJoint p x r g s).fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hSecond : (linearObservationJoint p x r g s).snd=posterior p r x := by
    unfold linearObservationJoint Measure.snd
    rw [Measure.map_map measurable_snd hJointMap]
    change ((posterior p r x).prod γ).map Prod.fst=_
    simp
  have hm : Measurable (shiftedCenter x r g) := by unfold shiftedCenter;fun_prop
  calc
    _ = shiftedPosteriorKernel p x r g s ∘ₘ ν := by
      change posteriorKernel p (r*s) ∘ₘ ν.map (shiftedCenter x r g)=_
      rw [←Measure.deterministic_comp_eq_map hm,Measure.comp_assoc,Kernel.comp_deterministic_eq_comap,shiftedPosteriorKernel]
    _ = (linearObservationJoint p x r g s).snd := by rw [e,Measure.snd_compProd]
    _ = _ := hSecond

/-- The genuine center-propagation kernel, evaluated at the original
state with the original posterior and a fresh Gaussian. -/
def step (p : Measure E) [IsProbabilityMeasure p] (r g : ℝ) : Kernel E E :=
  ((Kernel.id : Kernel E E) ×ₖ (posteriorKernel p r ×ₖ Kernel.const E γ)).map
    (fun w : E×(E×E)=>(1-g^2) • w.1+g^2 • w.2.1+(r*g*Real.sqrt (1-g^2)) • w.2.2)

theorem step_apply (p : Measure E) [IsProbabilityMeasure p] {r : ℝ} (hr : 0<r) (g : ℝ) (x : E) :
    step p r g x=fromPrior p x r g (Real.sqrt (1-g^2)) := by
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have HM : Measurable (fun w : E×(E×E)=>(1-g^2) • w.1+g^2 • w.2.1+
      (r*g*Real.sqrt (1-g^2)) • w.2.2) := by fun_prop
  rw [step,Kernel.map_apply _ HM,Kernel.prod_apply,Kernel.id_apply,Kernel.prod_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map HM (by fun_prop),posteriorKernel_apply,
    law p x r g _ hr]
  rfl

theorem kernel_identity (p : Measure E) [IsProbabilityMeasure p] {r g : ℝ} (hr : 0<r) (hg : |g|<1) :
    posteriorKernel p (r*Real.sqrt (1-g^2)) ∘ₖ step p r g=posteriorKernel p r := by
  ext x s hs : 2
  rw [Kernel.comp_apply,step_apply p hr g x,single p x hr hg,posteriorKernel_apply]

/-- This is the exact posterior mixture telescoping operation in
eq:impl-path, at any entering center distribution. Quantitative
comparison with fitted/native centers is a separate use. -/
theorem mix (p ν : Measure E) [IsProbabilityMeasure p] {r g : ℝ} (hr : 0<r) (hg : |g|<1) :
    posteriorKernel p (r*Real.sqrt (1-g^2)) ∘ₘ (step p r g ∘ₘ ν)=posteriorKernel p r ∘ₘ ν := by
  rw [Measure.comp_assoc,kernel_identity p hr hg]

end
end ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath
#print axioms ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath.single
#print axioms ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath.mix
