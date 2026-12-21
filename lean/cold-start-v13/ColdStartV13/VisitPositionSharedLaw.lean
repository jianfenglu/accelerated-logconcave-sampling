import ColdStartV13.ConditionalLawMap

namespace ColdStartV13.VisitPositionSharedLaw
open MeasureTheory Filter
open scoped MeasureTheory
open ColdStartV13.ConditionalLawMap
noncomputable section

variable {Ω Ω' A B F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [MeasurableEq F]

/-- A realized score regression transfers from a direct low source to a
chronological low source with the identical joint chart law. The mark,
observation and output need only factor through the common chart; neither
realization map needs to be injective. -/
theorem condExp_same_chart_law
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    {φ : Ω→A} (hφ : Measurable φ) {ψ : Ω'→A} (hψ : Measurable ψ)
    (hLaw : μ.map φ = ν.map ψ)
    {Y : A→B} (hY : Measurable Y) {f g : A→F}
    (hf : Integrable f (ν.map ψ)) (hg : StronglyMeasurable g)
    (hG : (g ∘ ψ) =ᵐ[ν] ν[f ∘ ψ | (inferInstance : MeasurableSpace B).comap (Y ∘ ψ)]) :
    (g ∘ φ) =ᵐ[μ] μ[f ∘ φ | (inferInstance : MeasurableSpace B).comap (Y ∘ φ)] := by
  let c := (ν.map ψ)[f | (inferInstance : MeasurableSpace B).comap Y]
  have hc : StronglyMeasurable c := stronglyMeasurable_condExp.mono hY.comap_le
  have hC := condExp_pullback ν hψ hY hf (g:=c) (ae_eq_refl c)
  have hP : (g ∘ ψ) =ᵐ[ν] (c ∘ ψ) := hG.trans hC.symm
  have hS : MeasurableSet {z : A | g z = c z} :=
    measurableSet_eq_fun hg.measurable hc.measurable
  have he : g =ᵐ[ν.map ψ] c := (ae_map_iff hψ.aemeasurable hS).2 hP
  exact condExp_pullback μ hφ hY (hLaw.symm ▸ hf) (hLaw.symm ▸ he)

end
end ColdStartV13.VisitPositionSharedLaw
