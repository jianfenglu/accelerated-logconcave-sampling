import ColdStartV13.ConditionalLawMap
import ColdStartV13.RetainedHeatNoiseScore
import ColdStartV13.TwoNoiseScoreProjection
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Exact joint bookkeeping for independent position heat and momentum OU. -/
namespace ColdStartV13.TwoNoiseScoreLaws
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.ConditionalLawMap ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.HeatNoiseScore ColdStartV13.TwoNoiseScoreProjection
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "Γ" => stdGaussian E
local notation "Ω₀" => (E×E)×E
local notation "Ω" => Ω₀×E

omit [BorelSpace E] in
/-- An independent Gaussian remains independent after conditioning on retained
data and rebracketing the product. -/
theorem compProd_prod_gaussian (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] :
    ((ν ⊗ₘ κ).prod Γ).map MeasurableEquiv.prodAssoc =
      ν ⊗ₘ (κ ×ₖ Kernel.const A Γ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun z : (A×E)×E => f (z.1.1,z.1.2,z.2)) :=
    hf.comp MeasurableEquiv.prodAssoc.measurable
  rw [lintegral_map hf MeasurableEquiv.prodAssoc.measurable]
  change (∫⁻ z : (A×E)×E, f (z.1.1,z.1.2,z.2) ∂((ν ⊗ₘ κ).prod Γ)) = _
  rw [lintegral_prod _ hF.aemeasurable,
    Measure.lintegral_compProd hF.lintegral_prod_right',Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hF' : Measurable (fun z : E×E => f (a,z)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.prod_apply,Kernel.const_apply,lintegral_prod _ hF'.aemeasurable]

/-- First rearrange the genuine phase-space coordinates for the heat score
conditional on the original, unrefreshed momentum. -/
def earlyRetainedRealization (z : Ω) : E×E×E :=
  (z.1.1.2,z.1.1.1,z.1.2)

/-- Regard the position noise as the last increment, conditional on the
already-refreshed momentum. The observation is unchanged since the two
physical updates use different independent Gaussian coordinates. -/
def lateRetainedRealization (ξ : ℝ) (z : Ω) : E×E×E :=
  ((latePhase ξ (z.1.1,z.2)).2,z.1.1.1,z.1.2)

def preheatLate (ξ : ℝ) (z : Ω₀) : E×E :=
  ((latePhase ξ z).2,z.1.1)

private theorem preheatLate_measurable (ξ : ℝ) : Measurable (preheatLate (E:=E) ξ) := by
  have h : Continuous (preheatLate (E:=E) ξ) := by unfold preheatLate latePhase; fun_prop
  exact h.measurable

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem earlyRetainedRealization_measurable :
    Measurable (earlyRetainedRealization : Ω → E×E×E) := by unfold earlyRetainedRealization; fun_prop

theorem lateRetainedRealization_measurable (ξ : ℝ) :
    Measurable (lateRetainedRealization (E:=E) ξ) := by
  have h : Continuous (lateRetainedRealization (E:=E) ξ) := by
    unfold lateRetainedRealization latePhase
    fun_prop
  exact h.measurable

private theorem map_interchange_noises (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] :
    ((ρ.prod Γ).prod Γ).map (fun z : Ω => ((z.1.1,z.2),z.1.2)) = (ρ.prod Γ).prod Γ := by
  let ψ : Ω → Ω :=
    (MeasurableEquiv.prodAssoc (α:=E×E) (β:=E) (γ:=E)).symm ∘
      Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc
  have hEq : ψ = fun z : Ω => ((z.1.1,z.2),z.1.2) := rfl
  rw [← hEq]
  change Measure.map (((MeasurableEquiv.prodAssoc (α:=E×E) (β:=E) (γ:=E)).symm ∘
      Prod.map id Prod.swap) ∘ MeasurableEquiv.prodAssoc) ((ρ.prod Γ).prod Γ) = _
  have hM : Measurable (Prod.map (id : E×E→E×E) (Prod.swap : E×E→E×E)) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  rw [← Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp hM)
      MeasurableEquiv.prodAssoc.measurable,(measurePreserving_prodAssoc ρ Γ Γ).map_eq,
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hM,
    ← Measure.map_prod_map ρ ((Γ).prod Γ) measurable_id measurable_swap,
    Measure.map_id,Measure.prod_swap,(measurePreserving_prodAssoc ρ Γ Γ).symm.map_eq]

/-- Early score observation law shares the real latent position and noise. -/
theorem map_earlyRetainedRealization (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] :
    ((ρ.prod Γ).prod Γ).map earlyRetainedRealization =
      (((ρ.map Prod.swap).prod Γ).map MeasurableEquiv.prodAssoc) := by
  change Measure.map (((MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×E×E) ∘
      Prod.map Prod.swap id) ∘ Prod.fst) ((ρ.prod Γ).prod Γ) = _
  have hM : Measurable (Prod.map (Prod.swap : E×E→E×E) (id : E→E)) :=
    (measurable_swap.comp measurable_fst).prodMk measurable_snd
  rw [← Measure.map_map (MeasurableEquiv.prodAssoc.measurable.comp hM) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul,
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable hM,
    ← Measure.map_prod_map ρ Γ measurable_swap measurable_id,Measure.map_id]

/-- Late score realization exactly has the momentum-observed latent law
and an independent first-noise copy. -/
theorem map_lateRetainedRealization (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (ξ : ℝ) :
    ((ρ.prod Γ).prod Γ).map (lateRetainedRealization ξ) =
      (((ρ.prod Γ).map (preheatLate ξ)).prod Γ).map MeasurableEquiv.prodAssoc := by
  have hσ : Measurable (fun z : Ω => ((z.1.1,z.2),z.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have hM : Measurable (Prod.map (preheatLate (E:=E) ξ) (id : E→E)) :=
    ((preheatLate_measurable ξ).comp measurable_fst).prodMk measurable_snd
  change Measure.map (((MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×E×E) ∘
      Prod.map (preheatLate ξ) id) ∘ (fun z : Ω => ((z.1.1,z.2),z.1.2))) ((ρ.prod Γ).prod Γ) = _
  rw [← Measure.map_map (MeasurableEquiv.prodAssoc.measurable.comp hM) hσ,
    map_interchange_noises,← Measure.map_map MeasurableEquiv.prodAssoc.measurable hM,
    ← Measure.map_prod_map (ρ.prod Γ) Γ (preheatLate_measurable ξ) measurable_id,Measure.map_id]

/-- Gaussian conditional score on an arbitrary realization of a retained
prior and an independent standard Gaussian. -/
theorem heatScore_from_realization {Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω') [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {φ : Ω' → A×(E×E)} (hφ : Measurable φ)
    (hMap : μ.map φ = ν ⊗ₘ (κ ×ₖ Kernel.const A Γ))
    (hX : Integrable (fun z : A×E => z.2) (ν ⊗ₘ κ))
    {v : ℝ} (hv : 0 < v) :
    μ[fun z => -(Real.sqrt v)⁻¹ • (φ z).2.2 |
      (inferInstance : MeasurableSpace (A×E)).comap
        (fun z => ((φ z).1,heatObservation v (φ z).2))] =ᵐ[μ]
      fun z => logDensityScore (κ (φ z).1) v (heatObservation v (φ z).2) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2
  let Y := fun z : A×(E×E) => (z.1,heatObservation v z.2)
  have hY0 : Measurable (heatObservation (E:=E) v) :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hY : Measurable Y := measurable_fst.prodMk (hY0.comp measurable_snd)
  let η := κ ×ₖ Kernel.const A Γ
  have hFi : Integrable f (μ.map φ) := by
    rw [hMap]
    have hm : Measurable (fun z : A×(E×E) => z.2.2) := measurable_snd.comp measurable_snd
    have hG : Integrable (fun z : E => -(Real.sqrt v)⁻¹ • z) Γ :=
      (show Integrable (id : E→E) Γ from IsGaussian.integrable_id).smul _
    apply (Measure.integrable_compProd_iff (show AEStronglyMeasurable f (ν ⊗ₘ η) from
      (hm.stronglyMeasurable.const_smul _).aestronglyMeasurable)).2
    have hη (a : A) : η a = (κ a).prod Γ := by dsimp only [η]; rw [Kernel.prod_apply,Kernel.const_apply]
    have hEq (a : A) : (∫ z, ‖f (a,z)‖ ∂(η a)) =
        ∫ z : E, ‖-(Real.sqrt v)⁻¹ • z‖ ∂Γ := by
      rw [hη,integral_prod _ (hG.norm.comp_snd (κ a))]
      simp [probReal_univ]
    refine ⟨Eventually.of_forall (fun a => ?_),?_⟩
    · rw [hη]
      exact hG.comp_snd (κ a)
    · simp_rw [hEq]
      exact integrable_const _
  have hCe : (fun z : A×(E×E) => logDensityScore (κ z.1) v (heatObservation v z.2))
      =ᵐ[μ.map φ] (μ.map φ)[f | (inferInstance : MeasurableSpace (A×E)).comap Y] := by
    rw [hMap]
    exact (retained_heat_score_noise ν κ hX hv).symm
  exact (condExp_pullback μ hφ hY hFi hCe).symm

/-- Adding noise only to momentum first does not change the latent
position integrability. -/
theorem map_preheatLate_position_integrable (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (ξ : ℝ) (hX : Integrable (Prod.fst : E×E → E) ρ) :
    Integrable (Prod.snd : E×E→E) ((ρ.prod Γ).map (preheatLate ξ)) :=
  (integrable_map_measure
    (measurable_snd.stronglyMeasurable.aestronglyMeasurable)
    (preheatLate_measurable ξ).aemeasurable).2 (hX.comp_fst Γ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem comap_swapped_output {Ω' : Type*} (Y : Ω'→E×E) :
    (inferInstance : MeasurableSpace (E×E)).comap (Prod.swap ∘ Y) =
      (inferInstance : MeasurableSpace (E×E)).comap Y := by
  rw [← MeasurableSpace.comap_comp]
  congr 1
  apply le_antisymm measurable_swap.comap_le
  have hS : (Prod.swap ∘ Prod.swap : E×E→E×E) = id := by funext z; cases z; rfl
  have h0 : (inferInstance : MeasurableSpace (E×E)).comap (Prod.swap : E×E→E×E) ≤
      (inferInstance : MeasurableSpace (E×E)) := measurable_swap.comap_le
  have hh := MeasurableSpace.comap_mono (g:= (Prod.swap : E×E→E×E)) h0
  rwa [MeasurableSpace.comap_comp,hS,MeasurableSpace.comap_id] at hh

/-- The observed log-density derivative before the OU refresh is the
actual conditional mean of minus the Gaussian position increment. -/
theorem early_absolute_score (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : Integrable (Prod.fst : E×E → E) ρ) {v : ℝ} (hv : 0 < v) :
    let μ := ((ρ.prod Γ).prod Γ)
    let p := ρ.map Prod.swap
    let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    μ[fun z : Ω => -(Real.sqrt v)⁻¹ • z.1.2 |
      (inferInstance : MeasurableSpace (E×E)).comap (earlyPhase v ∘ Prod.fst)] =ᵐ[μ]
        fun z => logDensityScore (p.condKernel z.1.1.2) v (earlyPhase v z.1).1 := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := ((ρ.prod Γ).prod Γ)
  let p := ρ.map Prod.swap
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hD : p.fst ⊗ₘ p.condKernel = p := p.disintegrate p.condKernel
  have hM : μ.map earlyRetainedRealization = p.fst ⊗ₘ (p.condKernel ×ₖ Kernel.const E Γ) := by
    have hEq := compProd_prod_gaussian p.fst p.condKernel
    rw [hD] at hEq
    exact (map_earlyRetainedRealization ρ).trans hEq
  have hXi : Integrable (fun z : E×E => z.2) (p.fst ⊗ₘ p.condKernel) := by
    rw [hD]
    exact (integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
      measurable_swap.aemeasurable).2 hX
  have hh := heatScore_from_realization μ p.fst p.condKernel earlyRetainedRealization_measurable hM hXi hv
  have hObs : (fun z : Ω => ((earlyRetainedRealization z).1,heatObservation v (earlyRetainedRealization z).2)) =
      Prod.swap ∘ (earlyPhase v ∘ Prod.fst) := rfl
  rw [hObs,comap_swapped_output] at hh
  exact hh

/-- Likewise after both noises, condition on the actual refreshed
momentum, whose latent prior is the disintegration of the momentum-only
observation law. -/
theorem late_absolute_score (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : Integrable (Prod.fst : E×E → E) ρ) (ξ : ℝ) {v : ℝ} (hv : 0 < v) :
    let μ := ((ρ.prod Γ).prod Γ)
    let p := (ρ.prod Γ).map (preheatLate ξ)
    let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff (preheatLate_measurable ξ).aemeasurable).2 inferInstance
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    μ[fun z : Ω => -(Real.sqrt v)⁻¹ • z.1.2 |
      (inferInstance : MeasurableSpace (E×E)).comap
        (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2))] =ᵐ[μ]
        fun z => logDensityScore (p.condKernel ((latePhase ξ (earlyPhase v z.1,z.2)).2))
          v (earlyPhase v z.1).1 := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := ((ρ.prod Γ).prod Γ)
  let p := (ρ.prod Γ).map (preheatLate ξ)
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff (preheatLate_measurable ξ).aemeasurable).2 inferInstance
  have hD : p.fst ⊗ₘ p.condKernel = p := p.disintegrate p.condKernel
  have hM : μ.map (lateRetainedRealization ξ) =
      p.fst ⊗ₘ (p.condKernel ×ₖ Kernel.const E Γ) := by
    have hEq := compProd_prod_gaussian p.fst p.condKernel
    rw [hD] at hEq
    exact (map_lateRetainedRealization ρ ξ).trans hEq
  have hXi : Integrable (fun z : E×E => z.2) (p.fst ⊗ₘ p.condKernel) := by
    rw [hD]
    exact map_preheatLate_position_integrable ρ ξ hX
  have hh := heatScore_from_realization μ p.fst p.condKernel (lateRetainedRealization_measurable ξ) hM hXi hv
  have hObs : (fun z : Ω => ((lateRetainedRealization ξ z).1,heatObservation v (lateRetainedRealization ξ z).2)) =
      Prod.swap ∘ (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2)) := rfl
  rw [hObs,comap_swapped_output] at hh
  exact hh

end
end ColdStartV13.TwoNoiseScoreLaws
