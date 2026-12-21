import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional expectation respects measurable changes of realization. -/
namespace ColdStartV13.ConditionalLawMap
open MeasureTheory Filter Set
open scoped MeasureTheory
noncomputable section

variable {A B Ω F : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An equality to a conditional mean transfers from a mapped law to its
original realization. No injectivity of the realization map is required. -/
theorem condExp_pullback (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ : Ω→A} (hφ : Measurable φ) {Y : A→B} (hY : Measurable Y)
    {f g : A→F} (hF : Integrable f (μ.map φ))
    (hG : g =ᵐ[μ.map φ] (μ.map φ)[f | (inferInstance : MeasurableSpace B).comap Y]) :
    (g ∘ φ) =ᵐ[μ] μ[f ∘ φ | (inferInstance : MeasurableSpace B).comap (Y ∘ φ)] := by
  let ν := μ.map φ
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have hYφ := hY.comp hφ
  have hFI : Integrable (f ∘ φ) μ :=
    (integrable_map_measure hF.aestronglyMeasurable hφ.aemeasurable).1 hF
  have hCI : Integrable (ν[f | (inferInstance : MeasurableSpace B).comap Y]) ν := integrable_condExp
  have hGI : Integrable (ν[f | (inferInstance : MeasurableSpace B).comap Y] ∘ φ) μ :=
    (integrable_map_measure hCI.aestronglyMeasurable hφ.aemeasurable).1 hCI
  refine ((hφ.quasiMeasurePreserving μ).ae_eq_comp hG).trans ?_
  have hStr : StronglyMeasurable[(inferInstance : MeasurableSpace B).comap (Y ∘ φ)]
      (ν[f | (inferInstance : MeasurableSpace B).comap Y] ∘ φ) := by
    have hφ' : @Measurable Ω A ((inferInstance : MeasurableSpace B).comap (Y ∘ φ))
      ((inferInstance : MeasurableSpace B).comap Y) φ :=
      measurable_iff_comap_le.mpr (by rw [MeasurableSpace.comap_comp])
    exact stronglyMeasurable_condExp.comp_measurable hφ'
  refine ae_eq_condExp_of_forall_setIntegral_eq hYφ.comap_le hFI
    (fun _ _ _ => hGI.integrableOn) ?_ hStr.aestronglyMeasurable
  intro s hs _
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨t,ht,rfl⟩
  have hs' : MeasurableSet (Y ⁻¹' t) := hY ht
  have hM : MeasurableSet[(inferInstance : MeasurableSpace B).comap Y] (Y ⁻¹' t) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨t,ht,rfl⟩
  change (∫ x in φ ⁻¹' (Y ⁻¹' t), ν[f | (inferInstance : MeasurableSpace B).comap Y] (φ x) ∂μ) =
    ∫ x in φ ⁻¹' (Y ⁻¹' t), f (φ x) ∂μ
  rw [← setIntegral_map hs' hCI.aestronglyMeasurable hφ.aemeasurable,
    ← setIntegral_map hs' hF.aestronglyMeasurable hφ.aemeasurable]
  exact setIntegral_condExp hY.comap_le hF hM

end
end ColdStartV13.ConditionalLawMap
