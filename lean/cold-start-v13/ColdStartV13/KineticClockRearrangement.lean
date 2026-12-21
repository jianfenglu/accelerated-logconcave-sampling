import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Exact probability-law rearrangements for the physical outgoing clock. -/
namespace ColdStartV13.KineticClockRearrangement
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {A B D T : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] [MeasurableSpace T]

/-- Independent refresh noise can be sampled before or after any
Markov draw based only on the physical pre-refresh state. -/
theorem draw_then_fresh (μ : Measure A) (ν : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel A B) [IsMarkovKernel κ] :
    ((μ ⊗ₘ κ).prod ν).map (fun z : (A×B)×D => ((z.1.1,z.2),z.1.2)) =
      (μ.prod ν) ⊗ₘ κ.comap (Prod.fst : A×D→A) measurable_fst := by
  let F := fun z : (A×B)×D => ((z.1.1,z.2),z.1.2)
  have hF : Measurable F := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  apply Measure.ext_of_lintegral
  intro f hf
  let G := fun z : (A×B)×D => f (F z)
  have hG : Measurable G := hf.comp hF
  let K : Kernel (A×D) B := κ.comap Prod.fst measurable_fst
  have hKG := hf.lintegral_kernel_prod_right' (κ:=K)
  rw [lintegral_map hf hF]
  change (∫⁻ z, G z ∂((μ ⊗ₘ κ).prod ν)) = ∫⁻ z, f z ∂((μ.prod ν) ⊗ₘ K)
  rw [lintegral_prod _ hG.aemeasurable,Measure.lintegral_compProd hf]
  have hGI := hG.lintegral_prod_right' (ν:=ν)
  rw [Measure.lintegral_compProd hGI,lintegral_prod _ hKG.aemeasurable]
  apply lintegral_congr
  intro a
  change (∫⁻ b, ∫⁻ d, f ((a,d),b) ∂ν ∂(κ a)) = ∫⁻ d, ∫⁻ b, f ((a,d),b) ∂(κ a) ∂ν
  apply lintegral_lintegral_swap
  exact (hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable

/-- Markov lifting commutes with a concrete measurable base realization. -/
theorem map_draw (μ : Measure A) [IsProbabilityMeasure μ] {φ : A→T} (hφ : Measurable φ)
    (κ : Kernel T B) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap φ hφ).map (fun z : A×B => (φ z.1,z.2)) =
      μ.map φ ⊗ₘ κ := by
  let F := fun z : A×B => (φ z.1,z.2)
  have hF : Measurable F := (hφ.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hF]
  change (∫⁻ z, (f ∘ F) z ∂(μ ⊗ₘ κ.comap φ hφ)) = _
  rw [Measure.lintegral_compProd (hf.comp hF),
    Measure.lintegral_compProd hf,lintegral_map (hf.lintegral_kernel_prod_right' (κ:=κ)) hφ]
  rfl

/-- Product lifting of two real measure-preserving deterministic maps. -/
theorem measurePreserving_prodMap {A' B' : Type*} [MeasurableSpace A'] [MeasurableSpace B']
    {μ : Measure A} {μ' : Measure A'} {ν : Measure B} {ν' : Measure B'}
    [SFinite μ] [SFinite ν] {f : A→A'} {g : B→B'}
    (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') := by
  refine ⟨hf.measurable.prodMap hg.measurable,?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable,hf.map_eq,hg.map_eq]

/-- Swapping the second and third of three identically distributed
independent noises leaves all three independent of the original phase. -/
theorem measurePreserving_swap_fresh (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun z : (A×(B×B))×B => ((z.1.1,(z.1.2.1,z.2)),z.1.2.2))
      ((μ.prod (ν.prod ν)).prod ν) ((μ.prod (ν.prod ν)).prod ν) := by
  let e₁ : ((A×(B×B))×B) ≃ᵐ A×((B×B)×B) := MeasurableEquiv.prodAssoc
  let e₂ : ((B×B)×B) ≃ᵐ B×(B×B) := MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving e₁ ((μ.prod (ν.prod ν)).prod ν) (μ.prod ((ν.prod ν).prod ν)) :=
    measurePreserving_prodAssoc μ (ν.prod ν) ν
  have h₂ : MeasurePreserving e₂ ((ν.prod ν).prod ν) (ν.prod (ν.prod ν)) :=
    measurePreserving_prodAssoc ν ν ν
  have h₃ : MeasurePreserving (Prod.map id Prod.swap : B×(B×B)→B×(B×B))
      (ν.prod (ν.prod ν)) (ν.prod (ν.prod ν)) :=
    measurePreserving_prodMap (MeasurePreserving.id ν) ⟨measurable_swap,Measure.prod_swap⟩
  have hi : MeasurePreserving e₂.symm (ν.prod (ν.prod ν)) ((ν.prod ν).prod ν) :=
    MeasurePreserving.symm e₂ h₂
  have hij : MeasurePreserving (e₂.symm ∘ (Prod.map id Prod.swap) ∘ e₂)
      ((ν.prod ν).prod ν) ((ν.prod ν).prod ν) := hi.comp (h₃.comp h₂)
  exact (MeasurePreserving.symm e₁ h₁).comp
    ((measurePreserving_prodMap (MeasurePreserving.id μ) hij).comp h₁)

end
end ColdStartV13.KineticClockRearrangement

#print axioms ColdStartV13.KineticClockRearrangement.draw_then_fresh
#print axioms ColdStartV13.KineticClockRearrangement.measurePreserving_swap_fresh
