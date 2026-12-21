import ColdStartV13.VisitRankOneGaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Entropy of the source conditioned Gaussian array at entry,
before any triangular observation map. The independent residual
does not cost relative entropy, and the readback recovers (X,P). -/
namespace ColdStartV13.ArrayInitialEntropy
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitRankOneGaussian
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def initialArray (P : Measure (E×E)) (J : E →L[ℝ] A) : Measure (E×A) :=
  (P.prod (stdGaussian A)).map (fun z => (z.1.1,replaceProjection J z.1.2 z.2))

set_option maxHeartbeats 800000 in
theorem initialArray_kl (P : Measure (E×E)) [IsProbabilityMeasure P]
    (ρ : Measure E) [IsProbabilityMeasure ρ] (J : E →L[ℝ] A)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ E) :
    klDiv (initialArray P J) (ρ.prod (stdGaussian A)) =
      klDiv P (ρ.prod (stdGaussian E)) := by
  let γ := stdGaussian E
  let γA := stdGaussian A
  let ν := γA.map (remainder J)
  let f : (E×E)×A → E×A := fun z => (z.1.1,z.2+J z.1.2)
  let T : (E×E)×A ≃ᵐ E×(E×A) := MeasurableEquiv.prodAssoc
  let g : E×A → E×E := fun z => (z.1,J.adjoint z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hr : Measurable (fun z : E×A => z.2+J z.1) := by fun_prop
  have hunpack (M : Measure (E×E)) [IsProbabilityMeasure M] : initialArray M J = (M.prod ν).map f := by
    unfold initialArray ν
    rw [← Measure.map_id (μ:=M),Measure.map_prod_map _ _ measurable_id (remainder J).continuous.measurable,
      Measure.map_map hf (measurable_id.prodMap (remainder J).continuous.measurable)]
    simp only [Measure.map_id]
    congr 1
    funext z
    exact congrArg (Prod.mk z.1.1) (replaceProjection_split J z.1.2 z.2)
  have hGauss : (γ.prod ν).map (fun z : E×A => z.2+J z.1) = γA := by
    have h := congrArg (Measure.map Prod.snd) (projection_joint_splits J hJ)
    rw [Measure.map_map measurable_snd (by fun_prop),Measure.map_map measurable_snd (by fun_prop)] at h
    change γA.map id = _ at h
    rwa [Measure.map_id,eq_comm] at h
  have hRef : ((ρ.prod γ).prod ν).map f = ρ.prod γA := by
    rw [← hGauss,← Measure.map_id (μ:=ρ),Measure.map_prod_map _ _ measurable_id hr]
    simp only [Measure.map_id]
    have hAssoc : (((ρ.prod γ).prod ν).map T) = ρ.prod (γ.prod ν) := Measure.prodAssoc_prod
    rw [← hAssoc,Measure.map_map (measurable_id.prodMap hr) T.measurable]
    rfl
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (remainder J).continuous.measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ((P.prod ν).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hRead (M : Measure (E×E)) [IsProbabilityMeasure M] : ((M.prod ν).map f).map g = M := by
    rw [Measure.map_map hg hf]
    have hR : ∀ᵐ z ∂ν, J.adjoint z = 0 := by
      unfold ν
      apply (ae_map_iff (remainder J).continuous.measurable.aemeasurable (measurableSet_eq_fun
        J.adjoint.continuous.measurable measurable_const)).2
      exact Filter.Eventually.of_forall (read_remainder_zero J hJ)
    have hR' : ∀ᵐ z ∂M.prod ν, J.adjoint z.2 = 0 := by
      have he : (M.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod,measure_univ,one_smul]
      exact ae_of_ae_map (f:=Prod.snd) (p:=fun z : A => J.adjoint z = 0)
        measurable_snd.aemeasurable (he.symm ▸ hR)
    have hfg : g ∘ f =ᵐ[M.prod ν] Prod.fst := by
      filter_upwards [hR'] with z hz
      change (z.1.1,J.adjoint (z.2+J z.1.2)) = z.1
      rw [map_add,hz,zero_add]
      congr 1
      exact DFunLike.congr_fun hJ z.1.2
    rw [Measure.map_congr hfg,Measure.map_fst_prod,measure_univ,one_smul]
  have hKL : klDiv (P.prod ν) ((ρ.prod γ).prod ν) = klDiv P (ρ.prod γ) := by
    rw [← Measure.compProd_const,← Measure.compProd_const,klDiv_compProd_left]
  rw [hunpack]
  refine le_antisymm ?_ ?_
  · rw [← hRef]
    exact (klDiv_map_le _ _ hf).trans_eq hKL
  · have h := klDiv_map_le ((P.prod ν).map f) (ρ.prod γA) hg
    rw [hRead,← hRef,hRead] at h
    rw [hRef] at h
    exact h

end
end ColdStartV13.ArrayInitialEntropy

