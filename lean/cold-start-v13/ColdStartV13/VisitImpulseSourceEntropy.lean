import ColdStartV13.SignedReferenceDefect
import ColdStartV13.VisitRankOneGaussian

namespace ColdStartV13.VisitImpulseSourceEntropy

open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitRankOneGaussian ColdStartV13.TauCetiPort
open scoped ENNReal
noncomputable section

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- An auxiliary independent probability contributes no relative entropy. -/
theorem prod_same (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (γ : Measure T) [IsProbabilityMeasure γ] : klDiv (P.prod γ) (Q.prod γ)=klDiv P Q := by
  rw [←Measure.compProd_const, ←Measure.compProd_const, klDiv_compProd_left]

/-- The actual rank-one replacement of a standard read into the
independent Gaussian bank gives the original Gaussian array law. -/
theorem replace_equilibrium {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    ((stdGaussian X).prod (stdGaussian E)).map
      (fun z : X×E=>replaceProjection Q z.1 z.2)=stdGaussian E := by
  let J := fun z : X×E=>z.2+Q z.1
  let R := remainder Q
  have hJ : Measurable J := by dsimp only [J];fun_prop
  have hR : Measurable R := R.continuous.measurable
  have he : (fun z : X×E=>replaceProjection Q z.1 z.2)=J ∘ Prod.map id R := by
    funext z
    exact replaceProjection_split Q z.1 z.2
  rw [he,← Measure.map_map hJ (measurable_id.prodMap hR),←Measure.map_prod_map _ _ measurable_id hR, Measure.map_id]
  have h := congrArg (Measure.map Prod.snd) (projection_joint_splits Q hQ)
  have hF : Measurable (fun z : E=>(Q.adjoint z,z)) := Q.adjoint.continuous.measurable.prodMk measurable_id
  have hS : Measurable (fun z : X×E=>(z.1,z.2+Q z.1)) := measurable_fst.prodMk hJ
  rw [Measure.map_map measurable_snd hF,Measure.map_map measurable_snd hS] at h
  change (stdGaussian E).map id = ((stdGaussian X).prod ((stdGaussian E).map R)).map J at h
  simpa only [Measure.map_id] using h.symm

variable {X E Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω]

/-- The true full array entering the comparison tree at unattenuated
precision. Included auxiliary tags are part of the Gaussian bank U. -/
def liftInput (P : Measure (X×X)) (ν : Measure Ω) (U : Ω→E) (Q : X→L[ℝ]E) : Measure (X×E) :=
  (P.prod ν).map (fun z : (X×X)×Ω=>(z.1.1,replaceProjection Q z.1.2 (U z.2)))

theorem phase_read (P : Measure (X×X)) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω→E) (hU : Measurable U) (Q : X→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    (liftInput P ν U Q).map (fun z=>(z.1,Q.adjoint z.2))=P := by
  let T := fun z : (X×X)×Ω=>(z.1.1,replaceProjection Q z.1.2 (U z.2))
  have hT : Measurable T := by dsimp only [T,replaceProjection];fun_prop
  unfold liftInput
  change ((P.prod ν).map T).map _=P
  rw [Measure.map_map (by fun_prop) hT]
  have he : (fun z : X×E=>(z.1,Q.adjoint z.2)) ∘ T = Prod.fst := by
    funext z
    simp only [Function.comp_apply,T,read_replacement Q hQ]
  rw [he,measurePreserving_fst.map_eq]

theorem lift_reference (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω→E) (hUm : Measurable U) (hU : HasLaw U (stdGaussian E) ν) (Q : X→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    liftInput (μ.prod (stdGaussian X)) ν U Q=μ.prod (stdGaussian E) := by
  let φ := fun z : X×Ω=>replaceProjection Q z.1 (U z.2)
  let ψ := fun z : X×E=>replaceProjection Q z.1 z.2
  have hφ : Measurable φ := by dsimp only [φ,replaceProjection];fun_prop
  have hψ : Measurable ψ := by dsimp only [ψ,replaceProjection];fun_prop
  have hh : φ=ψ ∘ Prod.map id U := rfl
  have hB : ((stdGaussian X).prod ν).map φ=stdGaussian E := by
    rw [hh,←Measure.map_map hψ (measurable_id.prodMap hUm),←Measure.map_prod_map _ _ measurable_id hUm,
      Measure.map_id,hU.map_eq]
    exact replace_equilibrium Q hQ
  calc
    _ = (μ.prod ((stdGaussian X).prod ν)).map (Prod.map id φ) := by
      unfold liftInput
      rw [←(measurePreserving_prodAssoc μ (stdGaussian X) ν).map_eq,
        Measure.map_map (measurable_id.prodMap hφ) MeasurableEquiv.prodAssoc.measurable]
      rfl
    _ = _ := by rw [←Measure.map_prod_map _ _ measurable_id hφ,Measure.map_id,hB]

/-- Both inequalities are data processing on literal source/read
maps. No assertion about a density at the unattenuated pad is needed. -/
theorem source_entropy (P : Measure (X×X)) [IsProbabilityMeasure P]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω→E) (hUm : Measurable U) (hU : HasLaw U (stdGaussian E) ν) (Q : X→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    klDiv (liftInput P ν U Q) (μ.prod (stdGaussian E))=klDiv P (μ.prod (stdGaussian X)) := by
  have hRef := lift_reference μ ν U hUm hU Q hQ
  let B := fun z : (X×X)×Ω=>(z.1.1,replaceProjection Q z.1.2 (U z.2))
  have hB : Measurable B := by dsimp only [B,replaceProjection];fun_prop
  let : IsProbabilityMeasure (liftInput P ν U Q) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (liftInput (μ.prod (stdGaussian X)) ν U Q) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  apply le_antisymm
  · rw [←hRef]
    exact (klDiv_map_le (P.prod ν) ((μ.prod (stdGaussian X)).prod ν) hB).trans_eq (prod_same P _ ν)
  · let R := fun z : X×E=>(z.1,Q.adjoint z.2)
    have hR : Measurable R := by dsimp only [R];fun_prop
    calc
      _ = klDiv ((liftInput P ν U Q).map R) ((liftInput (μ.prod (stdGaussian X)) ν U Q).map R) := by
        exact congrArg₂ klDiv (phase_read P ν U hUm Q hQ).symm
          (phase_read (μ.prod (stdGaussian X)) ν U hUm Q hQ).symm
      _ ≤ klDiv (liftInput P ν U Q) (liftInput (μ.prod (stdGaussian X)) ν U Q) :=
        klDiv_map_le _ _ hR
      _ = _ := by rw [hRef]

end
end ColdStartV13.VisitImpulseSourceEntropy

#print axioms ColdStartV13.VisitImpulseSourceEntropy.source_entropy

