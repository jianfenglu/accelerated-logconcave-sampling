import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticMarginalFisher
import ColdStartV13.V13HeatRuleFiniteMoment

/-! The exact marginal Fisher after the physical position noise is no
larger than the actual position-score energy retaining momentum. -/
namespace ColdStartV13.KineticIntermediateFisher
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.KineticMarginalFisher ColdStartV13.V13HeatRule
open ColdStartV13.HeatRuleMoments ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.TwoNoiseScoreProjection ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore
open scoped ProbabilityTheory MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "Γ" => stdGaussian E
local notation "Ω" => ((E×E)×E)×E

theorem intermediate_marginal_fisher_le (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : MemLp (Prod.fst : E×E→E) 2 ρ) (q : Measure E) [IsProbabilityMeasure q]
    {v : ℝ} (hv : 0 < v) {L : NNReal} (hS : LipschitzWith L (logDensityScore q v)) :
    relativeFisher ρ.fst q v ≤ intermediatePositionEnergy ρ v q := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let u := ρ.map Prod.swap
  let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let κ := u.condKernel
  let μ := (ρ.prod Γ).prod Γ
  let η := u.fst ⊗ₘ (κ ×ₖ Kernel.const E Γ)
  let f := fun z : E×(E×E) => ‖logDensityScore (κ z.1) v (heatObservation v z.2) -
    logDensityScore q v (heatObservation v z.2)‖^2
  have hD : u.fst ⊗ₘ κ = u := u.disintegrate κ
  have hm : μ.map earlyRetainedRealization = η := by
    have hh := compProd_prod_gaussian u.fst κ
    rw [hD] at hh
    exact (map_earlyRetainedRealization ρ).trans hh
  have hfM : StronglyMeasurable f := by
    have hY : Measurable (heatObservation (E:=E) v) :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    have hZ : Measurable (fun z : E×(E×E) => (z.1,heatObservation v z.2)) :=
      measurable_fst.prodMk (hY.comp measurable_snd)
    have h1 := (measurable_conditional_logScore κ hv).comp_measurable hZ
    have hZ' : Measurable (fun z : E×(E×E) => ((),heatObservation v z.2)) :=
      measurable_const.prodMk (hY.comp measurable_snd)
    have h2 := (measurable_conditional_logScore (Kernel.const Unit q) hv).comp_measurable hZ'
    exact (h1.sub h2).norm.pow 2
  have hU : Integrable (Prod.snd : E×E→E) (u.fst ⊗ₘ κ) := by
    rw [hD]
    exact (integrable_map_measure continuous_snd.aestronglyMeasurable measurable_swap.aemeasurable).2
      (hX.integrable (by norm_num))
  have hRaw := rawRelativeScore_memLp ρ hX hS
  let a := fun z : E×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2 - logDensityScore q v (heatObservation v z.2)
  have hA : Measurable a := by
    unfold a heatObservation
    exact (measurable_snd.snd.const_smul _).sub
      (hS.continuous.measurable.comp (measurable_snd.fst.add (measurable_snd.snd.const_smul _)))
  have hA₂ : MemLp a 2 η := by
    rw [← hm]
    exact (memLp_map_measure_iff hA.aestronglyMeasurable earlyRetainedRealization_measurable.aemeasurable).2
      (hRaw.comp_fst Γ)
  have hM := marginal_relativeFisher_le u.fst κ q hv hU hA₂
  have hP : (u.fst ⊗ₘ κ).snd = ρ.fst := by
    rw [hD,Measure.snd,Measure.map_map measurable_snd measurable_swap]
    rfl
  rw [hP] at hM
  have hIntegral : (∫ z, f z ∂η) = intermediatePositionEnergy ρ v q := by
    rw [← hm,integral_map earlyRetainedRealization_measurable.aemeasurable hfM.aestronglyMeasurable]
    rfl
  change relativeFisher ρ.fst q v ≤ ∫ z, f z ∂η at hM
  rwa [hIntegral] at hM

end
end ColdStartV13.KineticIntermediateFisher

#print axioms ColdStartV13.KineticIntermediateFisher.intermediate_marginal_fisher_le

#assert_standard_axioms ColdStartV13.KineticIntermediateFisher.intermediate_marginal_fisher_le
