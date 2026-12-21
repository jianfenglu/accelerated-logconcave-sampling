import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticActualFiniteIteration
import ColdStartV13.KineticScheduledTerminalNumbers

/-! Insert the actual finite-history kinetic iteration into v13's
dyadic moderate-branch terminal entropy budget. -/
namespace ColdStartV13.KineticScheduledTerminalEntropy
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticActualFiniteIteration
open ColdStartV13.KineticScheduledTerminalNumbers ColdStartV13.Precision ColdStartV13.GibbsCurvature
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem actual_scheduled_terminal_KL
    (F : Frame p q L (Space d)) (n : ℕ)
    {A cutoff : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hA : 262144 ≤ A) (hκ : 1 ≤ κ)
    (hκu : κ ≤ size d ε ^ cutoff) (hε : 0 < ε) (hε₁ : ε ≤ 1/4)
    {V : Space d→ℝ} (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (E : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hM : ∀ j, Measurable (E j)) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let η := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    (∫ k, E 0 k ∂pastLaw 0) ≤ 8*(d:ℝ)*(L:ℝ) →
    (∀ j≤N, Integrable (E j) (pastLaw j) ∧
      ∀ᵐ k ∂pastLaw j, (sourcePhaseEntropy F n θ j (gibbs V) k ≠ ⊤) ∧
        0 ≤ E j k ∧ (sourcePhaseEntropy F n θ j (gibbs V) k).toReal ≤ 8*E j k) →
    (∀ j<N,
      lengthPairTape[fun z => E (j+1) (pastLengths (j+1) z) |
        (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
          fun z => (1-θ/131072)*E j (pastLengths j z)+2*η^2) →
    (∫⁻ k, sourcePhaseEntropy F n θ N (gibbs V) k ∂pastLaw N) ≤ ENNReal.ofReal (2*η) := by
  intro s K L η θ N hE0 hB hC
  have hEpos : 0 ≤ (∫ k, E 0 k ∂pastLaw 0) :=
    integral_nonneg_of_ae ((hB 0 (Nat.zero_le N)).2.mono fun _ h => h.2.1)
  obtain ⟨hθ,hθ₁,hη,hSmall,hCap⟩ :=
    selected_kinetic_terminal_numbers hAB hA hκ hκu hε hε₁ hEpos hE0
  exact (kinetic_finite_average_kl F n N hθ hθ₁ hIV E hM
    (fun j hj => (hB j hj).1) (fun j hj => (hB j hj).2) hC).trans
    (ENNReal.ofReal_le_ofReal hCap)

end
end ColdStartV13.KineticScheduledTerminalEntropy

#print axioms ColdStartV13.KineticScheduledTerminalEntropy.actual_scheduled_terminal_KL

#assert_standard_axioms ColdStartV13.KineticScheduledTerminalEntropy.actual_scheduled_terminal_KL
