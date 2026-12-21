import ColdStartV13.VisitImpulseFixedMeanProductJoin

namespace ColdStartV13.VisitImpulseFixedMeanOuterL1
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
variable {A B P Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Y]

/-- In the same original product parameters as in the signed sampled
Fubini identity, average out only the old position and the raw
conditional tape. The two retained outer variables are jointly L¹. -/
theorem actual (μ : Measure A) (ν : Measure B) (π : Measure P)
    [SFinite μ] [SFinite ν] [SFinite π]
    (κ : Kernel ((A×B)×P) Y) [IsMarkovKernel κ]
    (f : ((A×B)×P)×Y→ℝ) (hf : Measurable f)
    (hI : Integrable f (((μ.prod ν).prod π) ⊗ₘ κ)) :
    Integrable (fun z : A×P=>∫ b,∫ y,f (((z.1,b),z.2),y)
        ∂κ ((z.1,b),z.2) ∂ν) (μ.prod π) := by
  let G : (A×B)×P→ℝ := fun z=>∫ y,f (z,y) ∂κ z
  have hGN : Integrable (fun z=>∫ y,‖f (z,y)‖ ∂κ z) ((μ.prod ν).prod π) :=
    ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
  have hG : Integrable G ((μ.prod ν).prod π) :=
    hGN.mono' hf.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      (ae_of_all _ (fun _=>norm_integral_le_integral_norm _))
  let E₁ : (A×B)×P≃ᵐA×(B×P) := MeasurableEquiv.prodAssoc
  let E₂ : A×(B×P)≃ᵐA×(P×B) :=
    (MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm
  let E₃ : A×(P×B)≃ᵐ(A×P)×B := MeasurableEquiv.prodAssoc.symm
  have h₁ : MeasurePreserving E₁ ((μ.prod ν).prod π) (μ.prod (ν.prod π)) :=
    measurePreserving_prodAssoc μ ν π
  have h₂ : MeasurePreserving E₂ (μ.prod (ν.prod π)) (μ.prod (π.prod ν)) := by
    refine ⟨E₂.measurable,?_⟩
    change (μ.prod (ν.prod π)).map (Prod.map id Prod.swap)=_
    rw [←Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,Measure.prod_swap]
  have h₃ : MeasurePreserving E₃ (μ.prod (π.prod ν)) ((μ.prod π).prod ν) :=
    MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (A×P)×B≃ᵐA×(P×B))
      (measurePreserving_prodAssoc μ π ν)
  let E := (E₁.trans E₂).trans E₃
  have hE : MeasurePreserving E ((μ.prod ν).prod π) ((μ.prod π).prod ν) :=
    h₃.comp (h₂.comp h₁)
  let H : (A×P)×B→ℝ := fun z=>G ((z.1.1,z.2),z.1.2)
  have he : H ∘ E=G := by funext z; rfl
  have hH : Integrable H ((μ.prod π).prod ν) :=
    (hE.integrable_comp_emb E.measurableEmbedding).mp (he.symm ▸ hG)
  exact hH.integral_prod_left

end
end ColdStartV13.VisitImpulseFixedMeanOuterL1
#print axioms ColdStartV13.VisitImpulseFixedMeanOuterL1.actual
