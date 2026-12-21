import ColdStartV13.StandardAxiomAudit
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Lift any position coupling through the fixed realization seeds. -/
namespace ColdStartV13.KineticSeedCouplings
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal MeasureTheory
noncomputable section
variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B]

private def seedKernel (K : Kernel E A) (L : Kernel E B) : Kernel (E×E) (A×B) :=
  K.comap Prod.fst measurable_fst ×ₖ L.comap Prod.snd measurable_snd

private instance seedKernel_markov (K : Kernel E A) (L : Kernel E B)
    [IsMarkovKernel K] [IsMarkovKernel L] : IsMarkovKernel (seedKernel K L) := by
  unfold seedKernel
  infer_instance

omit [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B] in
private theorem seedKernel_first (γ : Measure (E×E)) [IsProbabilityMeasure γ]
    (K : Kernel E A) (L : Kernel E B) [IsMarkovKernel K] [IsMarkovKernel L] :
    (γ ⊗ₘ seedKernel K L).map (fun z : (E×E)×(A×B) => (z.1.1,z.2.1)) = γ.fst ⊗ₘ K := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hX : Measurable (fun z : (E×E)×(A×B) => (z.1.1,z.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hf' : Measurable (fun z : (E×E)×(A×B) => f (z.1.1,z.2.1)) := hf.comp hX
  rw [lintegral_map hf hX,Measure.lintegral_compProd hf',Measure.lintegral_compProd hf]
  change _ = ∫⁻ x, (∫⁻ y, f (x,y) ∂K x) ∂(γ.map Prod.fst)
  rw [lintegral_map hf.lintegral_kernel_prod_right' measurable_fst]
  apply lintegral_congr
  intro z
  rw [seedKernel,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]
  have hsec : Measurable (fun b : A×B => f (z.1,b.1)) := hf.comp
    (measurable_const.prodMk measurable_fst)
  rw [lintegral_prod _ hsec.aemeasurable]
  simp

omit [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B] in
private theorem seedKernel_second (γ : Measure (E×E)) [IsProbabilityMeasure γ]
    (K : Kernel E A) (L : Kernel E B) [IsMarkovKernel K] [IsMarkovKernel L] :
    (γ ⊗ₘ seedKernel K L).map (fun z : (E×E)×(A×B) => (z.1.2,z.2.2)) = γ.snd ⊗ₘ L := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hX : Measurable (fun z : (E×E)×(A×B) => (z.1.2,z.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hf' : Measurable (fun z : (E×E)×(A×B) => f (z.1.2,z.2.2)) := hf.comp hX
  rw [lintegral_map hf hX,Measure.lintegral_compProd hf',Measure.lintegral_compProd hf]
  change _ = ∫⁻ x, (∫⁻ y, f (x,y) ∂L x) ∂(γ.map Prod.snd)
  rw [lintegral_map hf.lintegral_kernel_prod_right' measurable_snd]
  apply lintegral_congr
  intro z
  rw [seedKernel,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]
  have hsec : Measurable (fun b : A×B => f (z.2,b.2)) := hf.comp
    (measurable_const.prodMk measurable_snd)
  rw [lintegral_prod _ hsec.aemeasurable]
  simp

variable [MeasurableEq E]

/-- Every exact output coupling arises from some coupling of the original
seed measures. This is a genuine two-sided disintegration using standard
Borel seeds and preserves the coupling, not just its marginals. -/
theorem exists_seed_coupling (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : A→E} {Y : B→E} (hX : Measurable X) (hY : Measurable Y)
    (γ : Measure (E×E)) [IsProbabilityMeasure γ]
    (hγX : γ.fst = μ.map X) (hγY : γ.snd = ν.map Y) :
    ∃ π : Measure (A×B), π.fst = μ ∧ π.snd = ν ∧
      π.map (fun z : A×B => (X z.1,Y z.2)) = γ := by
  let F := fun a : A => (X a,a)
  let G := fun b : B => (Y b,b)
  have hF : Measurable F := hX.prodMk measurable_id
  have hG : Measurable G := hY.prodMk measurable_id
  let MX := μ.map F
  let MY := ν.map G
  let : IsProbabilityMeasure MX :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure MY :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  let K := MX.condKernel
  let L := MY.condKernel
  let J := γ ⊗ₘ seedKernel K L
  let π := J.map Prod.snd
  let AX := fun z : (E×E)×(A×B) => (z.1.1,z.2.1)
  let AY := fun z : (E×E)×(A×B) => (z.1.2,z.2.2)
  have hAX : Measurable AX := (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hAY : Measurable AY := (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hMX : MX.fst = μ.map X := by unfold MX Measure.fst; rw [Measure.map_map measurable_fst hF]; rfl
  have hMY : MY.fst = ν.map Y := by unfold MY Measure.fst; rw [Measure.map_map measurable_fst hG]; rfl
  have hJX : J.map AX = MX := by
    rw [seedKernel_first γ K L,hγX,← hMX,Measure.disintegrate]
  have hJY : J.map AY = MY := by
    rw [seedKernel_second γ K L,hγY,← hMY,Measure.disintegrate]
  have hXae : ∀ᵐ z : E×A ∂MX, X z.2 = z.1 := by
    apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun (hX.comp measurable_snd) measurable_fst)).2
    exact Eventually.of_forall fun _ => rfl
  have hYae : ∀ᵐ z : E×B ∂MY, Y z.2 = z.1 := by
    apply (ae_map_iff hG.aemeasurable (measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst)).2
    exact Eventually.of_forall fun _ => rfl
  have hGraphX : ∀ᵐ z ∂J, X z.2.1 = z.1.1 :=
    (show MeasurePreserving AX J MX from ⟨hAX,hJX⟩).quasiMeasurePreserving.ae hXae
  have hGraphY : ∀ᵐ z ∂J, Y z.2.2 = z.1.2 :=
    (show MeasurePreserving AY J MY from ⟨hAY,hJY⟩).quasiMeasurePreserving.ae hYae
  refine ⟨π,?_,?_,?_⟩
  · unfold π Measure.fst
    rw [Measure.map_map measurable_fst measurable_snd]
    change J.map (Prod.snd ∘ AX) = μ
    rw [← Measure.map_map measurable_snd hAX,hJX]
    unfold MX
    rw [Measure.map_map measurable_snd hF]
    exact Measure.map_id
  · unfold π Measure.snd
    rw [Measure.map_map measurable_snd measurable_snd]
    change J.map (Prod.snd ∘ AY) = ν
    rw [← Measure.map_map measurable_snd hAY,hJY]
    unfold MY
    rw [Measure.map_map measurable_snd hG]
    exact Measure.map_id
  · have hXY : Measurable (fun z : A×B => (X z.1,Y z.2)) :=
      (hX.comp measurable_fst).prodMk (hY.comp measurable_snd)
    unfold π
    rw [Measure.map_map hXY measurable_snd]
    have hEq : ((fun z : A×B => (X z.1,Y z.2)) ∘ Prod.snd) =ᵐ[J] Prod.fst := by
      filter_upwards [hGraphX,hGraphY] with z hx hy
      exact Prod.ext hx hy
    rw [Measure.map_congr hEq]
    exact Measure.fst_compProd γ (seedKernel K L)

end
end ColdStartV13.KineticSeedCouplings

#print axioms ColdStartV13.KineticSeedCouplings.exists_seed_coupling

#assert_standard_axioms ColdStartV13.KineticSeedCouplings.exists_seed_coupling
