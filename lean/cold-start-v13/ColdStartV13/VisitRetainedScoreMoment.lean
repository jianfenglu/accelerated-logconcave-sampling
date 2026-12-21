import ColdStartV13.RetainedHeatNoiseScore
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import ColdStartV13.VisitActualArrayEnvelope

/-! Absolute score moments under the *actual* retained Gaussian
observation. Regression and the fixed fresh-Gaussian marginal give
all finite moments, including the manuscript's fourth moment,
independently of the retained conditional prior. -/
namespace ColdStartV13.VisitRetainedScoreMoment
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.RetainedHeatNoiseScore ColdStartV13.HeatNoiseScore
open scoped ENNReal ProbabilityTheory MeasureTheory

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable section

omit [BorelSpace E] in
theorem retained_fresh_noise_marginal (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] :
    let η := κ ×ₖ Kernel.const A (stdGaussian E)
    (ν ⊗ₘ η).map (fun z : A×(E×E) => z.2.2) = stdGaussian E := by
  intro η
  let N := fun z : A×(E×E) => z.2.2
  have hM : Measurable N := measurable_snd.comp measurable_snd
  change (ν ⊗ₘ η).map N = _
  ext s hs
  rw [Measure.map_apply hM hs, Measure.compProd_apply (hM hs)]
  have hS (a : A) : Prod.mk a ⁻¹' (N ⁻¹' s) = (Set.univ : Set E) ×ˢ s := by
    ext z
    simp [N]
  have hη (a : A) : η a = (κ a).prod (stdGaussian E) := by
    dsimp only [η]
    rw [Kernel.prod_apply, Kernel.const_apply]
  simp_rw [hS, hη, Measure.prod_prod, measure_univ, one_mul]
  simp

/-- Every retained absolute heat score has all finite Lᵖ moments.
The positive variance and a first moment of the prior suffice. -/
theorem retained_heat_absolute_score_memLp (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ]
    (hX : Integrable (fun z : A×E => z.2) (ν ⊗ₘ κ)) {v : ℝ} (hv : 0 < v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpfin : p ≠ ∞) :
    let η := κ ×ₖ Kernel.const A (stdGaussian E)
    let μ := ν ⊗ₘ η
    let Z := fun z : A×(E×E) => (z.1,heatObservation v z.2)
    MemLp (fun w : A×E => logDensityScore (κ w.1) v w.2) p (μ.map Z) := by
  intro η μ Z
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let N := fun z : A×(E×E) => z.2.2
  have hN : Measurable N := measurable_snd.comp measurable_snd
  have hm : μ.map N = stdGaussian E := retained_fresh_noise_marginal ν κ
  have hg : MemLp (id : E → E) p (stdGaussian E) := IsGaussian.memLp_id _ _ hpfin
  rw [← hm] at hg
  have hh : MemLp N p μ :=
    (memLp_map_measure_iff (by fun_prop) hN.aemeasurable).1 hg
  have hNoise : MemLp (fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2) p μ :=
    hh.const_smul _
  have hY : Measurable (heatObservation (E:=E) v) :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hZ : Measurable Z := measurable_fst.prodMk (hY.comp measurable_snd)
  let f := fun w : A×E => logDensityScore (κ w.1) v w.2
  have hf : StronglyMeasurable f := measurable_conditional_logScore κ hv
  refine (memLp_map_measure_iff hf.aestronglyMeasurable hZ.aemeasurable).2 ?_
  have he := retained_heat_score_noise ν κ hX hv
  exact (hNoise.condExp hp).ae_eq he

omit [MeasurableSpace A] in
theorem heat_absolute_score_memLp (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hρ : Integrable (id : E → E) ρ) {v : ℝ} (hv : 0 < v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpfin : p ≠ ∞) :
    MemLp (logDensityScore ρ v) p (ColdStartV13.HeatTail.heatLaw ρ v) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := ρ.prod (stdGaussian E)
  let Y := heatObservation (E:=E) v
  have hY : Measurable Y :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hf : StronglyMeasurable (logDensityScore ρ v) := by
    have hh := measurable_conditional_logScore (Kernel.const Unit ρ) hv
    simpa [Function.comp_def] using hh.comp_measurable
      (measurable_const.prodMk measurable_id : Measurable (fun y : E => ((),y)))
  have hN : MemLp (fun z : E×E => -(Real.sqrt v)⁻¹ • z.2) p μ :=
    ((IsGaussian.memLp_id (stdGaussian E) p hpfin).comp_snd ρ).const_smul _
  change MemLp (logDensityScore ρ v) p (μ.map Y)
  apply (memLp_map_measure_iff hf.aestronglyMeasurable hY.aemeasurable).2
  exact (hN.condExp hp).ae_eq (gaussian_heat_score_noise ρ hρ hv)

open ColdStartV13.VisitActualArrayEnvelope ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning

omit [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual fixed-history next position, not a substitute model,
has all finite absolute score moments at its true heat variance. -/
theorem scheduled_position_absolute_score_memLp {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ × ℝ) (j : ℕ) :
    let v := (length (history j).1 (history j).2)^2
    let μ := (phaseLaw F depth ξ history (j+1)).map Prod.fst
    ∃ ρ : Measure (Space d), IsProbabilityMeasure ρ ∧
      μ = ColdStartV13.HeatTail.heatLaw ρ v ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → MemLp (logDensityScore ρ v) p μ := by
  intro v μ
  obtain ⟨ρ,hρP,hM,hμ⟩ := phaseLaw_is_heat_observation F depth ξ history j
  let : IsProbabilityMeasure ρ := hρP
  have hρ : Integrable (id : Space d → Space d) ρ := by
    obtain ⟨a,ha,hA⟩ := hM
    obtain ⟨B,hB,hPoly⟩ := polynomial_le_positive_gaussian ha 1
    refine (hA.const_mul B).mono' ?_ (ae_of_all _ (fun x => ?_))
    · exact stronglyMeasurable_id.aestronglyMeasurable
    · exact (show ‖x‖ ≤ (1+‖x‖)^1 by simp).trans (hPoly _ (norm_nonneg _))
  have hv : 0 < v := pow_pos (length_pos _ _) _
  refine ⟨ρ,hρP,hμ,fun p hp hpfin => ?_⟩
  change μ = ColdStartV13.HeatTail.heatLaw ρ v at hμ
  rw [hμ]
  exact heat_absolute_score_memLp ρ hρ hv hp hpfin

end
end ColdStartV13.VisitRetainedScoreMoment
#print axioms ColdStartV13.VisitRetainedScoreMoment.retained_fresh_noise_marginal
#print axioms ColdStartV13.VisitRetainedScoreMoment.retained_heat_absolute_score_memLp

#print axioms ColdStartV13.VisitRetainedScoreMoment.heat_absolute_score_memLp
#print axioms ColdStartV13.VisitRetainedScoreMoment.scheduled_position_absolute_score_memLp
