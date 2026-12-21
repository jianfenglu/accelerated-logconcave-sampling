import ColdStartV13.KineticActualConditionalContraction
import ColdStartV13.KineticTerminal

/-! Downstream source-level conversion of the conditional recurrence to
the scalar terminal KL estimate. -/
namespace ColdStartV13.KineticActualIteration
open Filter MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticSourceClockFamily ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.KineticActualConditionalContraction ColdStartV13.GibbsCurvature
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

theorem integrate_source_conditional_step {e : ∀ j : ℕ, (Fin j→ℝ)→ℝ}
    (j : ℕ) (hM : ∀ i, Measurable (e i)) (hI : ∀ i, Integrable (e i) (pastLaw i))
    {r δ : ℝ}
    (hCond : lengthPairTape[fun z => e (j+1) (pastLengths (j+1) z) |
      (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
      fun z => r*e j (pastLengths j z)+δ) :
    (∫ k, e (j+1) k ∂(pastLaw (j+1))) ≤ r*(∫ k, e j k ∂(pastLaw j))+δ := by
  let f := e (j+1) ∘ KineticLengthHistoryLaw.appendScalar j
  have hApp := KineticLengthHistoryLaw.appendScalar_measurePreserving j
  have hM₁ : Measurable f := (hM (j+1)).comp hApp.measurable
  let g := fun k : Fin j→ℝ => r*e j k+δ
  have hM₂ : Measurable g := ((hM j).const_mul r).add_const δ
  have hMM : Measurable (fun k => ∫ s, f (k,s) ∂KineticLengthHistoryLaw.lengthScalarLaw) :=
    hM₁.stronglyMeasurable.integral_prod_right'.measurable
  have hSet := measurableSet_le hMM hM₂
  have hT := ColdStartV13.KineticConditionalHistoryClock.condExp_on_fresh_source_length j
    (hM (j+1)) (hI (j+1))
  have hLift : ∀ᵐ z ∂lengthPairTape,
      (∫ s, f (pastLengths j z,s) ∂KineticLengthHistoryLaw.lengthScalarLaw) ≤ g (pastLengths j z) := by
    filter_upwards [hT,hCond] with t ht hc
    exact ht.ge.trans hc
  have hF := (ae_map_iff (pastLengths_measurable j).aemeasurable hSet).2 hLift
  have hInt : Integrable f ((pastLaw j).prod KineticLengthHistoryLaw.lengthScalarLaw) := by
    apply (integrable_map_measure (hM (j+1)).aestronglyMeasurable hApp.measurable.aemeasurable).1
    rw [hApp.map_eq]
    exact hI (j+1)
  have hG : Integrable g (pastLaw j) := ((hI j).const_mul r).add (integrable_const δ)
  have hStep := integral_mono_ae hInt.integral_prod_left hG hF
  rw [KineticLengthHistoryLaw.integral_actual_length_history j (hI (j+1))]
  unfold g at hStep
  rw [integral_add ((hI j).const_mul r) (integrable_const δ),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hStep
  exact hStep

variable {p d : ℕ} {q L : ℝ}

theorem kinetic_controls_actual_entropy
    (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {V : Space d→ℝ} (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (C : ClockFamily d) (ell : ℝ) (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ)
    (j : ℕ) (k : Fin j→ℝ)
    (hFin : sourcePhaseEntropy F n ξ j (gibbs V) k ≠ ⊤)
    (hLo : (sourceMomentumEntropy F n ξ j (gibbs V) k+
        sourceRegularizer F n ξ V ell j k)/4 ≤ Hsharp j k-sourcePositionEntropy F n ξ j (gibbs V) k)
    (hRange : Hsharp j k/2 ≤ sourceKineticEnergy F n ξ V C ell Hsharp j k) :
    0 ≤ sourceKineticEnergy F n ξ V C ell Hsharp j k ∧
    (sourcePhaseEntropy F n ξ j (gibbs V) k).toReal ≤
      8*sourceKineticEnergy F n ξ V C ell Hsharp j k := by
  let ρ := gibbs V
  let μ := pastKernel F n ξ j k
  let H := (sourcePhaseEntropy F n ξ j ρ k).toReal
  let hx := sourcePositionEntropy F n ξ j ρ k
  let K := sourceMomentumEntropy F n ξ j ρ k
  let R := sourceRegularizer F n ξ V ell j k
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  let : IsProbabilityMeasure μ := (pastKernel_markov F n ξ j).isProbabilityMeasure k
  have hK : 0 ≤ K := by
    have hFin' : klDiv μ (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := hFin
    have he := (phase_conditional_entropy_eq μ ρ (stdGaussian (Space d)) hFin').2.2
    change 0 ≤ (klDiv μ (ρ.prod (stdGaussian (Space d)))).toReal-(klDiv μ.fst ρ).toReal
    rw [← he]
    exact ENNReal.toReal_nonneg
  have hR : 0 ≤ R := by
    change 0 ≤ ell^2/128*canonicalFisher F n ξ V j k+ξ*K
    exact add_nonneg (mul_nonneg (by positivity) (canonicalFisher_nonneg F n ξ V j k))
      (mul_nonneg hξ hK)
  have hEQ : H = hx+K := by unfold H hx K sourceMomentumEntropy; ring
  have hX : 0 ≤ hx := ENNReal.toReal_nonneg
  change (K+R)/4 ≤ Hsharp j k-hx at hLo
  change 0 ≤ _ ∧ H ≤ _
  constructor <;> linarith only [hLo,hRange,hK,hR,hEQ,hX]

end
end ColdStartV13.KineticActualIteration

#print axioms ColdStartV13.KineticActualIteration.integrate_source_conditional_step
#print axioms ColdStartV13.KineticActualIteration.kinetic_controls_actual_entropy
