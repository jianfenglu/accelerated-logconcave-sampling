import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.VisitMeanForceOriginalPairProjection

namespace ColdStartV13.VisitEdropRawGaussianCoupling
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitImpulseSourceEntropy
open ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitMeanForceGaussianPairRows ColdStartV13.VisitMeanForceOriginalPairProjection
noncomputable section
variable {m n k d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d

/-- Same original latent standard law under two actual observable reads:
both retain the same X,P and perform the same rank-one replacement. -/
theorem liftInput_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Λ : Measure (X×X)) [SFinite Λ] (ν : Measure Ω) [SFinite ν]
    (ν' : Measure Ω') [SFinite ν'] {U : Ω→A} {V : Ω'→A}
    (hU : Measurable U) (hV : Measurable V) (h : ν.map U=ν'.map V)
    (Q : X→L[ℝ]A) : liftInput Λ ν U Q=liftInput Λ ν' V Q := by
  let f : (X×X)×A→X×A := fun z=>(z.1.1,replaceProjection Q z.1.2 z.2)
  have hf : Measurable f := by unfold f replaceProjection; fun_prop
  have hU' : Measurable (Prod.map (id : X×X→X×X) U) := measurable_id.prodMap hU
  have hV' : Measurable (Prod.map (id : X×X→X×X) V) := measurable_id.prodMap hV
  change (Λ.prod ν).map (f ∘ Prod.map id U)=(Λ.prod ν').map (f ∘ Prod.map id V)
  rw [←Measure.map_map hf hU',←Measure.map_map hf hV',
    ←Measure.map_prod_map _ _ measurable_id hU,←Measure.map_prod_map _ _ measurable_id hV,
    Measure.map_id,h]

/-- Project the first array of the true original two-array source at
the same original momentum P, then gather the tagged native rows.
The result is the literal lifted input law with the same X,P, not
the probability law of a re-created deterministic input. -/
theorem gathered (Λ : Measure (X×X)) [SFinite Λ]
    (j : Fin m ↪ (Fin n⊕Fin k)) (l : Fin n ↪ Fin m)
    (hl : ∀a,j (l a)=Sum.inl a)
    (hr : ∀a,a∉Finset.univ.map l→∃b,j a=Sum.inr b) (u : Fin n→ℝ) :
    let ν := (stdGaussian (ArraySpace n d)).prod (stdGaussian (ArraySpace k d))
    (Λ.prod ν).map (fun z : (X×X)×(ArraySpace n d×ArraySpace k d)=>
      (z.1.1,gather j (replaceProjection (lift u) z.1.2 z.2.1,z.2.2))) =
      liftInput Λ (stdGaussian A) id (lift (column j u)) := by
  intro ν
  calc
    _ = liftInput Λ ν (gather j) (lift (column j u)) := by
      unfold liftInput
      apply Measure.map_congr
      filter_upwards with z
      exact Prod.ext rfl (VisitMeanForceOriginalPairProjection.actual j l hl hr u z.1.2 z.2)
    _ = _ := by
      refine liftInput_eq Λ ν (stdGaussian A) (gather_measurable j) measurable_id ?_ _
      rw [Measure.map_id]
      exact VisitMeanForceGaussianPairRows.actual j

end
end ColdStartV13.VisitEdropRawGaussianCoupling
#print axioms ColdStartV13.VisitEdropRawGaussianCoupling.gathered
