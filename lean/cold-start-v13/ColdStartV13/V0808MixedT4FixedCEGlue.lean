import ColdStartV13.ConditionalFibres
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitParametricRetainedMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Lift the exact one-row fibre CE on a retained-array slice to the native
retained-position payoff. This is only a conditional-expectation receiver:
no numeric moment, smoothness, or spectral premise is paid here. -/
namespace ColdStartV13.V0808MixedT4FixedCEGlue
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.VisitParametricRetainedMap (retainingMap retainingMap_apply noisy_retainingMap_law)
noncomputable section

variable {A S Z W : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Z]
  [MeasurableSpace W] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem assoc_const (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A S) [IsMarkovKernel K] (γ : Measure Z) [IsProbabilityMeasure γ] :
    (((ν ⊗ₘ K).prod γ).map
      (MeasurableEquiv.prodAssoc : ((A×S)×Z) ≃ᵐ A×(S×Z)))=
       ν ⊗ₘ (K.prod (Kernel.const A γ)) := by
  let L := K.prod (Kernel.const A γ)
  let F : A×(S×Z)→S×Z := Prod.snd
  have h := noisy_retainingMap_law ν K γ (F:=F) measurable_snd
  change (((ν ⊗ₘ K).prod γ).map
    (MeasurableEquiv.prodAssoc : ((A×S)×Z) ≃ᵐ A×(S×Z)))=
      ν ⊗ₘ retainingMap L F at h
  have hK : retainingMap L F=L := by
    ext a U _
    rw [retainingMap_apply L (F:=F) measurable_snd]
    change ((L a).map id) U=(L a) U
    rw [Measure.map_id]
  exact h.trans (congrArg (fun J=>ν ⊗ₘ J) hK)

/-- Given the exact lower law on each original side, map the actual
retained-array plus fresh-noise law onto the exact lower observation. -/
theorem map_read (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A Z) [IsMarkovKernel K] (J : Kernel A S) [IsMarkovKernel J]
    (read : Z→S) (hr : Measurable read)
    (h : ∀ᵐ a ∂ν,(K a).map read=J a) :
    (ν ⊗ₘ K).map (fun z : A×Z=>(z.1,read z.2))=ν ⊗ₘ J := by
  let R := fun z : A×Z=>(z.1,read z.2)
  have hR : Measurable R := measurable_fst.prodMk (hr.comp measurable_snd)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hR]
  change (∫⁻ z : A×Z,(f ∘ R) z ∂ν ⊗ₘ K)=∫⁻ z : A×S,f z ∂ν ⊗ₘ J
  rw [Measure.lintegral_compProd (hf.comp hR),Measure.lintegral_compProd hf]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  let fa := fun s : S=>f (a,s)
  have hfa : Measurable fa := hf.comp measurable_prodMk_left
  change (∫⁻ z,fa (read z) ∂K a)=∫⁻ s,fa s ∂J a
  rw [←ha,lintegral_map hfa hr]

omit [MeasurableSpace W] in
theorem payoff (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A Z) [IsMarkovKernel K]
    (read : Z→S) (hr : Measurable read)
    (Uhi : A×Z→W) (Ulo : A×S→W) (hM : StronglyMeasurable Ulo)
    (B : A×S→W→L[ℝ]ℝ) (hB : StronglyMeasurable B) :
    let μ := ν ⊗ₘ K
    let R := fun z : A×Z=>(z.1,read z.2)
    Integrable Uhi μ →
    (∀ᵐ a ∂ν,(fun z=>Ulo (a,read z)) =ᵐ[K a]
      (K a)[fun z=>Uhi (a,z) | (inferInstance : MeasurableSpace S).comap read]) →
    Integrable (fun z=>B (R z) (Uhi z)) μ →
    Integrable (fun r=>B r (Ulo r)) (μ.map R) ∧
    (∫ r,B r (Ulo r) ∂μ.map R)=(∫ z,B (R z) (Uhi z) ∂μ) := by
  intro μ R hU hFib hRaw
  let mA : MeasurableSpace (A×Z) := inferInstance
  let mS : MeasurableSpace (A×S) := inferInstance
  have hR : @Measurable (A×Z) (A×S) mA mS R :=
    measurable_fst.prodMk (hr.comp measurable_snd)
  let Eval : W→L[ℝ](W→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ
  let F := fun z : A×Z=>B (R z) (Uhi z)
  let G := fun r : A×S=>B r (Ulo r)
  let μlo : Measure[mS] (A×S) := @Measure.map (A×Z) (A×S) mA mS R μ
  change Integrable G μlo ∧ (∫ r,G r ∂μlo)=∫ z,F z ∂μ
  have hG : StronglyMeasurable G :=
    Eval.continuous₂.comp_stronglyMeasurable (hM.prodMk hB)
  have hPush : Integrable G μlo ↔ Integrable (G ∘ R) μ :=
    integrable_map_measure hG.aestronglyMeasurable hR.aemeasurable
  have hMap : (∫ r,G r ∂μlo)=∫ z,G (R z) ∂μ :=
    integral_map hR.aemeasurable hG.aestronglyMeasurable
  let m := mS.comap R
  have hm : m≤mA := hR.comap_le
  have hl : @Measurable (A×Z) (A×S) m mS R := Measurable.of_comap_le le_rfl
  have hBT : StronglyMeasurable[m] (fun z=>B (R z)) := hB.comp_measurable hl
  have hCE : μ[Uhi | m] =ᵐ[μ] Ulo ∘ R :=
    (ConditionalFibres.conditional_of_fibres ν K hr hU hM hFib).symm
  have hBilin : μ[F | m] =ᵐ[μ] G ∘ R := by
    have h := condExp_bilin_of_stronglyMeasurable_right
      (m:=m) (mΩ:=mA) (μ:=μ) Eval hBT hRaw hU
    exact h.trans (hCE.mono fun z hz=>by
      change μ[Uhi | m] z=Ulo (R z) at hz
      exact congrArg (B (R z)) hz)
  refine ⟨hPush.2 ((integrable_condExp (m:=m) (μ:=μ) (f:=F)).congr hBilin),?_⟩
  calc
    _ = ∫ z,G (R z) ∂μ := hMap
    _ = ∫ z,(μ[F | m]) z ∂μ := integral_congr_ae hBilin.symm
    _ = _ := integral_condExp hm

end
end ColdStartV13.V0808MixedT4FixedCEGlue
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedCEGlue.assoc_const
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedCEGlue.map_read
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedCEGlue.payoff
