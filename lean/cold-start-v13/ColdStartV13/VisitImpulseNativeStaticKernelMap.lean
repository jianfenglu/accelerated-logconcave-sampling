import ColdStartV13.VisitImpulseNativeStaticFibreLaw

namespace ColdStartV13.VisitImpulseNativeStaticKernelMap
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
noncomputable section

variable {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]

/-- Reindex or restrict only the observed native tape, keeping the
actual retained phase (X) and its conditional law unchanged. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel X A) [IsMarkovKernel K] (f : A→B) (hf : Measurable f) :
    (P ⊗ₘ K).map (Prod.map id f)=P ⊗ₘ K.map f := by
  let : IsMarkovKernel (K.map f) := Kernel.IsMarkovKernel.map K hf
  let T : X×A→X×B := Prod.map id f
  have hT : Measurable T := measurable_id.prodMap hf
  change (P ⊗ₘ K).map T=P ⊗ₘ K.map f
  ext s hs
  rw [←lintegral_indicator_one hs,←lintegral_indicator_one hs]
  let g : X×B→ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  change (∫⁻ p,g p ∂(P ⊗ₘ K).map T)=∫⁻ p,g p ∂P ⊗ₘ K.map f
  rw [lintegral_map hg hT]
  let pay : X×A→ℝ≥0∞ := g ∘ T
  change (∫⁻ p,pay p ∂P ⊗ₘ K)=∫⁻ p,g p ∂P ⊗ₘ K.map f
  rw [Measure.lintegral_compProd (hg.comp hT),Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply _ hf]
  have hx : Measurable (fun b : B=>g (x,b)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_map hx hf).symm

end
end ColdStartV13.VisitImpulseNativeStaticKernelMap
#print axioms ColdStartV13.VisitImpulseNativeStaticKernelMap.actual
