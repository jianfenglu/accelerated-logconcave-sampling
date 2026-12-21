import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticJointTransport

/-! A joint endpoint kernel on parameter and old position. -/
namespace ColdStartV13.KineticJointTransportDisintegrated
open MeasureTheory ProbabilityTheory
open ColdStartV13.KineticJointTransport ColdStartV13.KineticVariancePlan ColdStartV13.TransportFromLSI
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {S A B E : Type*} [MeasurableSpace S] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty A] [Nonempty B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]

/-- This simultaneously chooses and disintegrates the endpoint plans
for every history, length and variance where common seed realizations
are supplied. It yields a single Markov sampler given parameter and
old position; no deterministic Monge map is needed. -/
theorem exists_joint_near_optimal_disintegrated (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsSeparable μ] [IsSeparable ν]
    {X : S×A→E} {Y : S×B→E} (hXM : Measurable X) (hYM : Measurable Y)
    (hXL : ∀ s, MemLp (fun a => X (s,a)) 2 μ) (hYL : ∀ s, MemLp (fun a => Y (s,a)) 2 ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ (J : Kernel S (E×E)) (C : Kernel (S×E) E),
      IsMarkovKernel J ∧ IsMarkovKernel C ∧ ∀ s,
      let p := μ.map (fun a => X (s,a))
      let q := ν.map (fun a => Y (s,a))
      (J s).fst = p ∧ (J s).snd = q ∧
      p ⊗ₘ C.comap (fun x : E => (s,x)) measurable_prodMk_left = J s ∧
      planCost (J s) ≤ primalHalfW2Sq p q+ENNReal.ofReal η := by
  obtain ⟨J,hJ,hSpec⟩ := exists_joint_near_optimal μ ν hXM hYM hXL hYL hη
  let : IsMarkovKernel J := hJ
  let C := J.condKernel
  refine ⟨J,C,hJ,inferInstance,fun s => ?_⟩
  obtain ⟨hs,hq,hcost⟩ := hSpec s
  refine ⟨hs,hq,?_,hcost⟩
  rw [← hs]
  apply Measure.ext
  intro t ht
  have H := congrArg (fun k : Kernel S (E×E) => k s t) (Kernel.disintegrate J C)
  rw [Measure.compProd_apply ht,← H,Kernel.compProd_apply ht]
  rfl

end
end ColdStartV13.KineticJointTransportDisintegrated

#print axioms ColdStartV13.KineticJointTransportDisintegrated.exists_joint_near_optimal_disintegrated

#assert_standard_axioms ColdStartV13.KineticJointTransportDisintegrated.exists_joint_near_optimal_disintegrated
