import ColdStartV13.VisitProjectionKernel
import ColdStartV13.VisitGaussianV0704Step09Chronology

namespace ColdStartV13.VisitGaussianV0704Step76DecoderUnmix
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section

section General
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

variable {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T]

/-- Stronger joint form: the original finite independent private
packets are not transformed at all by the projection replacement. -/
theorem keep (μ : Measure Z) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : F→L[ℝ] E) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ F)
    (src : Z→E×T) (hsrc : Measurable src) (h : HasLaw src ((stdGaussian E).prod ν) μ) :
    HasLaw (fun w : F×Z=>(replaceProjection J w.1 (src w.2).1,(src w.2).2))
      ((stdGaussian E).prod ν) ((stdGaussian F).prod μ) := by
  let Q := fun w : F×Z => (w.1,src w.2)
  have hQ : HasLaw Q ((stdGaussian F).prod ((stdGaussian E).prod ν)) ((stdGaussian F).prod μ) := by
    have hMeas : Measurable Q := measurable_fst.prodMk (hsrc.comp measurable_snd)
    refine ⟨hMeas.aemeasurable,?_⟩
    change ((stdGaussian F).prod μ).map (Prod.map id src)=_
    rw [←Measure.map_prod_map _ _ measurable_id hsrc,Measure.map_id,h.map_eq]
  let pre := (measurePreserving_prodAssoc (stdGaussian F) (stdGaussian E) ν).symm MeasurableEquiv.prodAssoc
  exact (((unmix J hJ).prod (MeasurePreserving.id ν)).comp pre).hasLaw.comp hQ

end General

/-- With independent standard momentum only for mixing the fixed-P
estimate, the actual root/physical cache array is unconditioned.
Decoder reads will project this full unconditioned array onto the
literal firstRoot / repeated-output-0 coordinate path. -/
theorem actual_array {d : ℕ} (C : Data d) (_t : ℕ) (g₁ g₂ : ℝ) :
    MeasurePreserving (fun p : Space d×A C=>
      replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) p.1 p.2)
        ((stdGaussian (Space d)).prod (stdGaussian (A C))) (stdGaussian (A C)) :=
  unmix _ (lift_isometry _ (actualDirection_unit_sum C.p1 _ g₁ g₂))

end
end ColdStartV13.VisitGaussianV0704Step76DecoderUnmix
#print axioms ColdStartV13.VisitGaussianV0704Step76DecoderUnmix.unmix
#print axioms ColdStartV13.VisitGaussianV0704Step76DecoderUnmix.keep
