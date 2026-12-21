import ColdStartV13.VisitProjectionKernel

/-! Checkpoint's exact rank-one unconditioning identity, independent of the
subsequent chronological cache-and-marks proof which instantiates it. -/
namespace ColdStartV13.V0704UnconditionedProjection
open ColdStartV13.VisitRankOneGaussian
open MeasureTheory ProbabilityTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
/-- Erasing a standard independent projected momentum yields the
original unconditioned standard array, exactly as a measure. -/
theorem unmix (J : F→L[ℝ] E)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ F) :
    MeasurePreserving (fun p : F×E=>replaceProjection J p.1 p.2)
      ((stdGaussian F).prod (stdGaussian E)) (stdGaussian E) := by
  let m := fun p : F×E=>p.2+J p.1
  have h : Measurable m := by unfold m;fun_prop
  have R := (remainder J).continuous.measurable
  refine ⟨(by unfold replaceProjection;fun_prop),?_⟩
  have H := congrArg Measure.snd (projection_joint_splits J hJ)
  rw [Measure.snd,Measure.snd,
    Measure.map_map measurable_snd (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop)] at H
  change (stdGaussian E).map (id : E→E)=
    ((stdGaussian F).prod ((stdGaussian E).map (remainder J))).map m at H
  rw [Measure.map_id] at H
  have hProd := Measure.map_prod_map (stdGaussian F) (stdGaussian E)
    (measurable_id : Measurable (id : F→F)) R
  rw [Measure.map_id] at hProd
  conv_rhs => rw [H,hProd,Measure.map_map h (measurable_id.prodMap R)]
  congr 1
  funext x
  exact replaceProjection_split J x.1 x.2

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
end ColdStartV13.V0704UnconditionedProjection
#print axioms ColdStartV13.V0704UnconditionedProjection.actual
