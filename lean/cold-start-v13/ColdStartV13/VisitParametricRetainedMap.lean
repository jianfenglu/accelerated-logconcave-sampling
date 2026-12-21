import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-! Parameter-preserving pushforward of a disintegrated law, including
a genuine independent auxiliary coordinate at each retained value. -/
namespace ColdStartV13.VisitParametricRetainedMap
open ProbabilityTheory MeasureTheory
open scoped ENNReal
noncomputable section
variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z]

def retainingMap (K : Kernel A X) (F : A×X → Y) : Kernel A Y :=
  ((Kernel.deterministic id measurable_id) ×ₖ K).map F

theorem retainingMap_apply (K : Kernel A X) [IsMarkovKernel K]
    {F : A×X → Y} (hF : Measurable F) (a : A) :
    retainingMap K F a = (K a).map (fun x => F (a,x)) := by
  rw [retainingMap,Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.deterministic_apply,
    Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left]
  rfl

theorem retainingMap_markov (K : Kernel A X) [IsMarkovKernel K]
    {F : A×X → Y} (hF : Measurable F) : IsMarkovKernel (retainingMap K F) := by
  unfold retainingMap
  exact Kernel.IsMarkovKernel.map _ hF

theorem noisy_retainingMap_law (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A X) [IsMarkovKernel K] (γ : Measure Z) [IsProbabilityMeasure γ]
    {F : A×(X×Z) → Y} (hF : Measurable F) :
    ((ν ⊗ₘ K).prod γ).map (fun z => (z.1.1,F (z.1.1,(z.1.2,z.2)))) =
      ν ⊗ₘ retainingMap (K.prod (Kernel.const A γ)) F := by
  let H := fun z : (A×X)×Z => (z.1.1,F (z.1.1,(z.1.2,z.2)))
  have hH : Measurable H := measurable_fst.fst.prodMk
    (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  let L := K.prod (Kernel.const A γ)
  let : IsMarkovKernel (retainingMap L F) := retainingMap_markov L hF
  change ((ν ⊗ₘ K).prod γ).map H = ν ⊗ₘ retainingMap L F
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hH]
  change (∫⁻ z : (A×X)×Z, g (H z) ∂(ν ⊗ₘ K).prod γ) = _
  have hGm : Measurable (fun z => g (H z)) := hg.comp hH
  rw [lintegral_prod _ hGm.aemeasurable,Measure.lintegral_compProd hGm.lintegral_prod_right',
    Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro a
  have hg' : Measurable (fun y => g (a,y)) := hg.comp (measurable_const.prodMk measurable_id)
  have hF' : Measurable (fun q : X×Z => F (a,q)) := hF.comp (measurable_const.prodMk measurable_id)
  rw [retainingMap_apply L hF,lintegral_map hg' hF',show L a = (K a).prod γ by
    simp only [L,Kernel.prod_apply,Kernel.const_apply]]
  exact (lintegral_prod _ (hg'.comp hF').aemeasurable).symm

end
end ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitParametricRetainedMap
#print axioms retainingMap_apply
#print axioms noisy_retainingMap_law
