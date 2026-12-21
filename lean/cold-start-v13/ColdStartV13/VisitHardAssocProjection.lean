import ColdStartV13.VisitHardAdjointPairInt
import ColdStartV13.VisitHardSourceWindow
import ColdStartV13.VisitHardSignedPrice

namespace ColdStartV13.VisitHardAssocProjection
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardSourceWindow ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {D₀ D₁ B E : Type*} [MeasurableSpace D₀] [MeasurableSpace D₁] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pull the actual projected test through a rebracketing of independent
noise, preserving the conditional sigma-algebra and not just the marginal. -/
theorem pull_projection (μ : Measure D₀) [IsProbabilityMeasure μ] (ν : Measure D₁) [IsProbabilityMeasure ν]
    (e : D₀ ≃ᵐ D₁) (he : MeasurePreserving e μ ν) (Z : D₁→B) (hZ : Measurable Z)
    (F : D₁→E) (hf : Integrable F ν) (g : B→E) (hg : StronglyMeasurable g)
    (hCE : ν[F | (inferInstance : MeasurableSpace B).comap Z] =ᵐ[ν] fun z => g (Z z)) :
    μ[(F ∘ e) | (inferInstance : MeasurableSpace B).comap (Z ∘ e)] =ᵐ[μ] fun z => g (Z (e z)) := by
  have hm := (hZ.comp e.measurable).comap_le
  have hgI : Integrable (g ∘ Z) ν := integrable_condExp.congr hCE
  have hf₀ := (he.integrable_comp_emb e.measurableEmbedding).2 hf
  have hg₀ := (he.integrable_comp_emb e.measurableEmbedding).2 hgI
  have hgM : StronglyMeasurable[(inferInstance : MeasurableSpace B).comap (Z ∘ e)] (g ∘ (Z ∘ e)) := hg.comp_measurable (comap_measurable _)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hf₀ (fun _ _ _ => hg₀.integrableOn) _ hgM.aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hh : MeasurableSet[(inferInstance : MeasurableSpace B).comap Z] (Z ⁻¹' t) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨t,ht,rfl⟩
  change (∫ x in e ⁻¹' (Z ⁻¹' t), (g ∘ Z) (e x) ∂μ) =
    (∫ x in e ⁻¹' (Z ⁻¹' t), F (e x) ∂μ)
  rw [he.setIntegral_preimage_emb e.measurableEmbedding,he.setIntegral_preimage_emb e.measurableEmbedding]
  exact (setIntegral_congr_ae (hZ ht) (hCE.symm.mono fun _ hz _ => hz)).trans
    (setIntegral_condExp hZ.comap_le hf hh)

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
theorem product_assoc (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (S×X) ≃ᵐ X×S) ((ν ⊗ₘ κ).prod Γ)
      (ν ⊗ₘ κ.prod (Kernel.const X Γ)) := by
  have hK : κ ⊗ₖ (Kernel.const S Γ) = κ.prod (Kernel.const X Γ) := by
    ext x t ht
    simp only [Kernel.compProd_apply ht,Kernel.prod_apply',ht,Kernel.const_apply]
  refine ⟨MeasurableEquiv.prodAssoc.measurable,?_⟩
  rw [←Measure.compProd_const,Measure.compProd_assoc',hK]

theorem raw_projection (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    {c a v : ℝ} (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1)
    (F : S→Y) (f : ℝ→S→Y) (hf : ProjectedMark ν κ c a v F f)
    (hL : ∀p∈Icc a (a+1), Continuous (f p)) :
    let μ := ν ⊗ₘ κ
    let raw := μ.prod Γ
    let read := fun p (z : S×X) => (z.1.1,lowerMomentum c v p z.1.2 z.2)
    ∀ᵐ p ∂bumpLaw a χ, raw[fun z : S×X => F z.1 | (inferInstance : MeasurableSpace S).comap (read p)]
      =ᵐ[raw] fun z => f p (read p z) := by
  intro μ raw read
  let η := ν ⊗ₘ κ.prod (Kernel.const X Γ)
  let e : (S×X) ≃ᵐ X×S := MeasurableEquiv.prodAssoc
  have hE := product_assoc ν κ
  have hFi : Integrable (fun z : X×S => F (z.1,z.2.1)) η :=
    (hE.integrable_comp_emb e.measurableEmbedding).1
      ((hf.highL2.integrable (by norm_num)).comp_fst Γ)
  have hCE := ae_mono (VisitHardSignedPrice.sign_weight_le a χ hχ) hf.condExp
  filter_upwards [hCE,bumpLaw_supported a χ] with p hp hs
  let Z := fun z : X×S => (z.1,observedPair (ouPrecisionClock c v p) z.2)
  have hm : Measurable Z := by unfold Z observedPair; fun_prop
  exact pull_projection raw η e hE Z hm (fun z : X×S => F (z.1,z.2.1)) hFi (f p)
    (hL p hs).stronglyMeasurable hp

end
end ColdStartV13.VisitHardAssocProjection
#print axioms ColdStartV13.VisitHardAssocProjection.raw_projection
