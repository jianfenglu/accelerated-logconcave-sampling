import ColdStartV13.KineticLengthHistoryLaw
import Mathlib.Probability.Kernel.CondDistrib
import ColdStartV13.StandardAxiomAudit

/-! The length average in the kinetic lemma is the conditional
expectation on the actual infinite scalar-length tape. -/
namespace ColdStartV13.KineticConditionalHistoryClock
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.RandomLengthDisintegration ColdStartV13.FixedHistoryKernel
open ColdStartV13.KineticLengthHistoryLaw
open scoped MeasureTheory ProbabilityTheory
noncomputable section

def lengthAppendKernel (j : ℕ) : Kernel (Fin j→ℝ) (Fin (j+1)→ℝ) :=
  frozenKernel lengthScalarLaw (appendScalar j) (appendScalar_measurePreserving j).measurable

instance lengthAppendKernel_markov (j : ℕ) : IsMarkovKernel (lengthAppendKernel j) := by
  unfold lengthAppendKernel
  infer_instance

theorem lengthAppendKernel_apply (j : ℕ) (h : Fin j→ℝ) :
    lengthAppendKernel j h = lengthScalarLaw.map (Fin.snoc h) := rfl

/-- The original length tape's pair of consecutive observed histories has
the canonical prefix product law, with a fresh scalar drawn exactly once. -/
theorem consecutive_length_histories_joint (j : ℕ) :
    lengthPairTape.map (fun h => (pastLengths j h,pastLengths (j+1) h)) =
      pastLaw j ⊗ₘ lengthAppendKernel j := by
  let R := fun h : Fin (j+1)→ℝ => ((fun i : Fin j => h i.castSucc),h)
  have hR : Measurable R :=
    (Measurable.of_eval (fun i : Fin j => measurable_pi_apply i.castSucc)).prodMk measurable_id
  have hE : (fun h => (pastLengths j h,pastLengths (j+1) h)) = R ∘ pastLengths (j+1) := rfl
  rw [hE,← Measure.map_map hR (pastLengths_measurable (j+1))]
  change (pastLaw (j+1)).map R = _
  rw [← (appendScalar_measurePreserving j).map_eq,
    Measure.map_map hR (appendScalar_measurePreserving j).measurable]
  have hh : R ∘ appendScalar j = (fun z : (Fin j→ℝ)×ℝ => (z.1,appendScalar j z)) := by
    funext z
    simp [R,appendScalar]
  rw [hh]
  exact jointLaw_eq_compProd _ _ _ (appendScalar_measurePreserving j).measurable

/-- Conditional expectation of any integrable observable at the next
source phase history is its scalar-length fibre average. -/
theorem condExp_on_fresh_source_length (j : ℕ) {f : (Fin (j+1)→ℝ)→ℝ}
    (hM : Measurable f) (hI : Integrable f (pastLaw (j+1))) :
    lengthPairTape[fun z => f (pastLengths (j+1) z) |
      (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] =ᵐ[lengthPairTape]
      fun z => ∫ s, f (Fin.snoc (pastLengths j z) s) ∂lengthScalarLaw := by
  let X := pastLengths j
  let Y := pastLengths (j+1)
  have hX := pastLengths_measurable j
  have hY := pastLengths_measurable (j+1)
  have hj := consecutive_length_histories_joint j
  change lengthPairTape.map (fun h => (X h,Y h)) = lengthPairTape.map X ⊗ₘ lengthAppendKernel j at hj
  have hc := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hj
  have hPull := (hX.quasiMeasurePreserving lengthPairTape).ae_eq_comp hc
  have hf : Integrable (fun z => f (Y z)) lengthPairTape :=
    (integrable_map_measure hI.aestronglyMeasurable hY.aemeasurable).mp hI
  have hCond := condExp_ae_eq_integral_condDistrib hX hY.aemeasurable hM.stronglyMeasurable hf
  refine hCond.trans ?_
  filter_upwards [hPull] with z hz
  have hk : condDistrib Y X lengthPairTape (X z) = lengthAppendKernel j (X z) := hz
  rw [hk,lengthAppendKernel_apply]
  have hF : Measurable (fun s : ℝ => appendScalar j (X z,s)) :=
    (appendScalar_measurePreserving j).measurable.comp (measurable_const.prodMk measurable_id)
  exact integral_map hF.aemeasurable hM.aestronglyMeasurable

/-- Pointwise conditional contraction on the genuine tape, ready for the
existing terminal integration argument. The supplied inequality is only
the length-fibre mean, not an assumed conditional-expectation inequality. -/
theorem source_length_mean_to_condExp (j : ℕ) {f : (Fin (j+1)→ℝ)→ℝ}
    (hM : Measurable f) (hI : Integrable f (pastLaw (j+1)))
    (g : (Fin j→ℝ)→ℝ)
    (hStep : ∀ᵐ h ∂pastLaw j, (∫ s, f (Fin.snoc h s) ∂lengthScalarLaw) ≤ g h) :
    lengthPairTape[fun z => f (pastLengths (j+1) z) |
      (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
      fun z => g (pastLengths j z) := by
  have hPull := ae_of_ae_map (pastLengths_measurable j).aemeasurable hStep
  filter_upwards [condExp_on_fresh_source_length j hM hI,hPull] with z hz hzz
  exact hz.le.trans hzz

end
end ColdStartV13.KineticConditionalHistoryClock

#print axioms ColdStartV13.KineticConditionalHistoryClock.condExp_on_fresh_source_length
#print axioms ColdStartV13.KineticConditionalHistoryClock.source_length_mean_to_condExp

#assert_standard_axioms ColdStartV13.KineticConditionalHistoryClock.consecutive_length_histories_joint
#assert_standard_axioms ColdStartV13.KineticConditionalHistoryClock.condExp_on_fresh_source_length
#assert_standard_axioms ColdStartV13.KineticConditionalHistoryClock.source_length_mean_to_condExp
