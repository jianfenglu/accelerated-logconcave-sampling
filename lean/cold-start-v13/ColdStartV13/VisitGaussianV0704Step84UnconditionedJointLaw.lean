import ColdStartV13.VisitGaussianV0704Step76DecoderUnmix

namespace ColdStartV13.VisitGaussianV0704Step84UnconditionedJointLaw
open ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitGaussianV0704Step76DecoderUnmix (unmix)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Integrate a jointly measured fixed-momentum trial without
discarding the unchanged shared original cache. In the decoder
application T contains the entire physical W table, extracted from
actual private packets, not independently appended to the runtime. -/
theorem actual (J : F→L[ℝ] E)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ F)
    (μ : Measure S) (νT : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure νT]
    (f : F×S→E×T) (hf : Measurable f)
    (fiber : ∀ p,HasLaw (fun w=>f (p,w))
      (((stdGaussian E).map (replaceProjection J p)).prod νT) μ) :
    HasLaw f ((stdGaussian E).prod νT) ((stdGaussian F).prod μ) := by
  let a := stdGaussian F
  let b := stdGaussian E
  let R := fun w : F×(E×T)=>(replaceProjection J w.1 w.2.1,w.2.2)
  have hR : Measurable R := by unfold R replaceProjection;fun_prop
  have hLaw : MeasurePreserving R (a.prod (b.prod νT)) (b.prod νT) :=
    (((unmix J hJ).prod (MeasurePreserving.id νT)).comp
      ((measurePreserving_prodAssoc a b νT).symm MeasurableEquiv.prodAssoc))
  refine ⟨hf.aemeasurable,?_⟩
  rw [←hLaw.map_eq]
  ext A hA
  rw [Measure.map_apply hf hA,Measure.map_apply hR hA,Measure.prod_apply (hf hA),Measure.prod_apply (hR hA)]
  apply lintegral_congr
  intro p
  have hp : Measurable (fun w=>f (p,w)) := hf.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (replaceProjection J p) := by unfold replaceProjection;fun_prop
  have hP : Measurable (fun w : E×T=>R (p,w)) := hR.comp (measurable_const.prodMk measurable_id)
  change μ ((fun w=>f (p,w)) ⁻¹' A)=(b.prod νT) ((fun w=>R (p,w)) ⁻¹' A)
  rw [←Measure.map_apply hp hA,←Measure.map_apply hP hA,(fiber p).map_eq]
  change ((b.map (replaceProjection J p)).prod νT) A =
    ((b.prod νT).map (Prod.map (replaceProjection J p) id)) A
  rw [←Measure.map_prod_map b νT hm measurable_id,Measure.map_id]

end
end ColdStartV13.VisitGaussianV0704Step84UnconditionedJointLaw
#print axioms ColdStartV13.VisitGaussianV0704Step84UnconditionedJointLaw.actual
