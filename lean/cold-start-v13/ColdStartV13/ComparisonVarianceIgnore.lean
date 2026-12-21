import ColdStartV13.ComparisonSlopeKernel

/-! A randomized variance selected from the history leaves the
conditional source expectation unchanged for position-force tests. -/
namespace ColdStartV13.ComparisonVarianceIgnore
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem dropUnusedCondition (η : Measure A) [IsProbabilityMeasure η]
    (clock : Kernel A B) [IsMarkovKernel clock]
    (κ : Kernel A C) [IsMarkovKernel κ] :
    ((η ⊗ₘ clock) ⊗ₘ κ.comap Prod.fst measurable_fst).map
      (fun z : (A×B)×C => (z.1.1,z.2)) = η ⊗ₘ κ := by
  apply Measure.ext_of_lintegral
  intro f hf
  let T := fun z : (A×B)×C => (z.1.1,z.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change (∫⁻ z, f z ∂((η ⊗ₘ clock) ⊗ₘ κ.comap Prod.fst measurable_fst).map T) = _
  rw [lintegral_map hf hT]
  change (∫⁻ z, (f ∘ T) z ∂((η ⊗ₘ clock) ⊗ₘ κ.comap Prod.fst measurable_fst)) = _
  rw [Measure.lintegral_compProd (hf.comp hT),Measure.lintegral_compProd hf]
  change (∫⁻ z, (∫⁻ y, f (z.1,y) ∂κ.comap Prod.fst measurable_fst z) ∂η ⊗ₘ clock) = _
  simp only [Kernel.comap_apply]
  have hm := hf.lintegral_kernel_prod_right' (κ:=κ)
  change (∫⁻ z, ((fun a => ∫⁻ y, f (a,y) ∂κ a) ∘ Prod.fst) z ∂η ⊗ₘ clock) = _
  rw [Measure.lintegral_compProd (hm.comp measurable_fst)]
  change (∫⁻ a, (∫⁻ _ : B, ∫⁻ y, f (a,y) ∂κ a ∂clock a) ∂η) = _
  simp only [lintegral_const,measure_univ,mul_one]

theorem integrable_dropUnusedCondition {D : Type*} [NormedAddCommGroup D]
    (η : Measure A) [IsProbabilityMeasure η] (clock : Kernel A B) [IsMarkovKernel clock]
    (κ : Kernel A C) [IsMarkovKernel κ] {f : A×C→D}
    (hI : Integrable f (η ⊗ₘ κ)) :
    Integrable (fun z : (A×B)×C => f (z.1.1,z.2))
      ((η ⊗ₘ clock) ⊗ₘ κ.comap Prod.fst measurable_fst) := by
  let T := fun z : (A×B)×C => (z.1.1,z.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have he : ((η ⊗ₘ clock) ⊗ₘ κ.comap Prod.fst measurable_fst).map T = η ⊗ₘ κ :=
    dropUnusedCondition η clock κ
  rw [← he] at hI
  exact (integrable_map_measure hI.aestronglyMeasurable hT.aemeasurable).1 hI

end
end ColdStartV13.ComparisonVarianceIgnore
