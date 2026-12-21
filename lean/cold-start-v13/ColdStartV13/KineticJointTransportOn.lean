import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticJointTransportDisintegrated

/-! The joint transport selector requires L² only on the actual support. -/
namespace ColdStartV13.KineticJointTransportOn
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.KineticJointTransportDisintegrated
open ColdStartV13.KineticVariancePlan ColdStartV13.TransportFromLSI
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {S A B E : Type*} [MeasurableSpace S] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty A] [Nonempty B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]

/-- In the physical application second moments are proved only on
the actual parameter support. Extending by zero elsewhere keeps the
one global Markov kernel and does not strengthen the source assumptions. -/
theorem exists_joint_near_optimal_on (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsSeparable μ] [IsSeparable ν]
    {D : Set S} (hD : MeasurableSet D)
    {X : S×A→E} {Y : S×B→E} (hXM : Measurable X) (hYM : Measurable Y)
    (hXL : ∀ s ∈ D, MemLp (fun a => X (s,a)) 2 μ)
    (hYL : ∀ s ∈ D, MemLp (fun a => Y (s,a)) 2 ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ (J : Kernel S (E×E)) (C : Kernel (S×E) E),
      IsMarkovKernel J ∧ IsMarkovKernel C ∧ ∀ s ∈ D,
      let p := μ.map (fun a => X (s,a))
      let q := ν.map (fun a => Y (s,a))
      (J s).fst = p ∧ (J s).snd = q ∧
      p ⊗ₘ C.comap (fun x : E => (s,x)) measurable_prodMk_left = J s ∧
      planCost (J s) ≤ primalHalfW2Sq p q+ENNReal.ofReal η := by
  classical
  let X' := (Prod.fst ⁻¹' D : Set (S×A)).indicator X
  let Y' := (Prod.fst ⁻¹' D : Set (S×B)).indicator Y
  have hXM' : Measurable X' := hXM.indicator (measurable_fst hD)
  have hYM' : Measurable Y' := hYM.indicator (measurable_fst hD)
  have hXeq (s : S) (hs : s ∈ D) : (fun a => X' (s,a)) = fun a => X (s,a) := by
    funext a
    exact indicator_of_mem (show (s,a) ∈ (Prod.fst ⁻¹' D : Set (S×A)) from hs) X
  have hYeq (s : S) (hs : s ∈ D) : (fun a => Y' (s,a)) = fun a => Y (s,a) := by
    funext a
    exact indicator_of_mem (show (s,a) ∈ (Prod.fst ⁻¹' D : Set (S×B)) from hs) Y
  have hXL' (s : S) : MemLp (fun a => X' (s,a)) 2 μ := by
    by_cases hs : s ∈ D
    · rw [hXeq s hs]
      exact hXL s hs
    · have hx : (fun a => X' (s,a)) = 0 := by
        funext a
        exact indicator_of_notMem (show (s,a) ∉ (Prod.fst ⁻¹' D : Set (S×A)) from hs) X
      rw [hx]
      exact MemLp.zero
  have hYL' (s : S) : MemLp (fun a => Y' (s,a)) 2 ν := by
    by_cases hs : s ∈ D
    · rw [hYeq s hs]
      exact hYL s hs
    · have hy : (fun a => Y' (s,a)) = 0 := by
        funext a
        exact indicator_of_notMem (show (s,a) ∉ (Prod.fst ⁻¹' D : Set (S×B)) from hs) Y
      rw [hy]
      exact MemLp.zero
  obtain ⟨J,C,hJ,hC,hSpec⟩ :=
    exists_joint_near_optimal_disintegrated μ ν hXM' hYM' hXL' hYL' hη
  refine ⟨J,C,hJ,hC,fun s hs => ?_⟩
  have h := hSpec s
  dsimp only at h
  rw [hXeq s hs,hYeq s hs] at h
  exact h

end
end ColdStartV13.KineticJointTransportOn

#print axioms ColdStartV13.KineticJointTransportOn.exists_joint_near_optimal_on

#assert_standard_axioms ColdStartV13.KineticJointTransportOn.exists_joint_near_optimal_on
