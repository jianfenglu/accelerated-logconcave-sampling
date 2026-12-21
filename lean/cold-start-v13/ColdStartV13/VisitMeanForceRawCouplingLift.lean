import ColdStartV13.KineticEndpointChange
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

namespace ColdStartV13.VisitMeanForceRawCouplingLift
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

private theorem map_first_joint (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel B C) [IsMarkovKernel K] {F : A→B} (hF : Measurable F) :
    (μ ⊗ₘ K.comap F hF).map (fun z : A×C=>(F z.1,z.2))=(μ.map F) ⊗ₘ K := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hM : Measurable (fun z : A×C=>(F z.1,z.2)) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable (fun z : A×C=>f (F z.1,z.2)) := hf.comp hM
  rw [lintegral_map hf hM,Measure.lintegral_compProd hG,Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right') hF]
  simp only [Kernel.comap_apply]

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]

/-- Lift an arbitrary already-priced plan on the actual zero-gain leaf
and the reference center to the original raw tape, preserving its entire
law. In particular the same deterministic raw gain transport may be
evaluated on the first coordinate of the lifted plan. The construction
is pointwise in the given phase state and precision, so it neither
selects a measurable optimum nor changes the native law. -/
theorem actual (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω→E) (hf : Measurable f)
    (π : Measure (E×E)) [IsProbabilityMeasure π] (hπ : π.fst=μ.map f) :
    ∃ J : Measure (Ω×E), J.fst=μ ∧ J.snd=π.snd ∧
      J.map (fun z=>(f z.1,z.2))=π := by
  let G := fun z:Ω=>(f z,z)
  let N := μ.map G
  have hG : Measurable G := hf.prodMk measurable_id
  let _ : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hN₀ : N.fst=μ.map f := by
    change (μ.map G).map Prod.fst=μ.map f
    exact Measure.map_map measurable_fst hG
  have hN₁ : N.snd=μ := by
    change (μ.map G).map Prod.snd=μ
    rw [Measure.map_map measurable_snd hG]
    change μ.map id=μ
    exact Measure.map_id
  let K := N.condKernel
  let L := π ⊗ₘ K.comap Prod.fst measurable_fst
  let P := fun z : (E×E)×Ω=>(z.1.1,z.2)
  have hP : Measurable P := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hLN : L.map P=N := by
    change (π ⊗ₘ K.comap Prod.fst measurable_fst).map P=N
    rw [show (π ⊗ₘ K.comap Prod.fst measurable_fst).map P=π.fst ⊗ₘ K
      from map_first_joint π K measurable_fst,hπ,←hN₀]
    exact N.disintegrate N.condKernel
  have hGraph : MeasurableSet {z : E×Ω | f z.2=z.1} := by
    change MeasurableSet ((fun z : E×Ω=>(f z.2,z.1)) ⁻¹' Set.diagonal E)
    exact isClosed_diagonal.measurableSet.preimage ((hf.comp measurable_snd).prodMk measurable_fst)
  have ha : ∀ᵐ z ∂N,f z.2=z.1 := by
    change ∀ᵐ z ∂μ.map G, f z.2=z.1
    exact (ae_map_iff hG.aemeasurable hGraph).2 (Filter.Eventually.of_forall (fun z=>by rfl))
  have ha' : ∀ᵐ z ∂L,f z.2=z.1.1 := by
    have h : ∀ᵐ z ∂L.map P,z∈{v : E×Ω | f v.2=v.1} := by rw [hLN]; exact ha
    exact (ae_map_iff hP.aemeasurable hGraph).mp h
  let F := fun z : (E×E)×Ω=>(z.2,z.1.2)
  have hF : Measurable F := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  let J := L.map F
  have hQ : Measurable (fun z : Ω×E=>(f z.1,z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have hLift : J.map (fun z=>(f z.1,z.2))=π := by
    change (L.map F).map (fun z=>(f z.1,z.2))=π
    rw [Measure.map_map hQ hF]
    have hEq : (fun z=> (f z.1,z.2)) ∘ F =ᵐ[L] Prod.fst := by
      filter_upwards [ha'] with z hz
      change (f z.2,z.1.2)=z.1
      exact Prod.ext hz rfl
    rw [Measure.map_congr hEq]
    exact Measure.fst_compProd π (K.comap Prod.fst measurable_fst)
  have hRaw : J.fst=μ := by
    have h0 : (L.map P).map Prod.snd=μ := by rw [hLN]; exact hN₁
    rw [Measure.map_map measurable_snd hP] at h0
    change (L.map F).map Prod.fst=μ
    rw [Measure.map_map measurable_fst hF]
    exact h0
  have href : J.snd=π.snd := by
    have h0 := congrArg (fun M : Measure (E×E)=>M.map Prod.snd) hLift
    rw [Measure.map_map measurable_snd hQ] at h0
    exact h0
  exact ⟨J,hRaw,href,hLift⟩
end
end ColdStartV13.VisitMeanForceRawCouplingLift
#print axioms ColdStartV13.VisitMeanForceRawCouplingLift.actual
