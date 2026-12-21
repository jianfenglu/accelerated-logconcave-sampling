import ColdStartV13.KineticConditionalHistoryClock
import ColdStartV13.StandardAxiomAudit

/-! The actual source-tape conditional recurrence averaged on the original
retained scalar law. No contraction, changed source law, or smallness bound
is needed to turn the existing conditional inequality into its mean. -/
namespace ColdStartV13.KineticActualIteration
open Filter MeasureTheory ProbabilityTheory
open ColdStartV13.RandomLengthDisintegration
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

end
end ColdStartV13.KineticActualIteration

#assert_standard_axioms ColdStartV13.KineticActualIteration.integrate_source_conditional_step
#print axioms ColdStartV13.KineticActualIteration.integrate_source_conditional_step
