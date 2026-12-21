import ColdStartV13.VisitImpulseNativeStaticPrecision
import ColdStartV13.VisitImpulseNativeStaticActualTape

namespace ColdStartV13.VisitImpulseNativeStaticNamedRaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitImpulseNativeStaticFibreLaw
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The finite input in the static tree is literally the named rawLaw
used by the original initial signed clock. The coordinates are
ordered differently only before the same actual attenuation draw. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (w : ℝ) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let j := Fin.last n
    let a := spareGain e j (precisionGain w)
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let τ := (baseMeasure d).prod (stdGaussian X)
    let B := fun z : X×(Realization d×X)=>
      attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) z.1
        (taggedArray tags z.2.1,z.2.2)
    rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ w =
      (Λ.prod τ).map (raw B) := by
  intro n tags η e j a Λ τ B
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let ρ := Λ.map (Prod.swap : X×X→X×X)
  let T : (X×X)×(Realization d×X)→(X×X)×(Realization d×X) := Prod.map Prod.swap id
  let B' : (X×X)×(Realization d×X)→State d (n+1) := fun z=>(z.1.2,B (z.1.1,z.2))
  have hB : Measurable B := by
    let f : X×(ArraySpace (n+1) d×X)→ArraySpace (n+1) d := fun z=>
      attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) z.1 z.2
    let g := fun z : X×(Realization d×X)=>(z.1,(taggedArray (d:=d) tags z.2.1,z.2.2))
    have hf : Measurable f := by unfold f attenuateSample replaceProjection; fun_prop
    have hg : Measurable g := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hf.comp hg
  have hB' : Measurable B' :=
    (measurable_snd.comp measurable_fst).prodMk
      (hB.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hT : Measurable T := measurable_swap.prodMap measurable_id
  have hρ : ρ.prod τ=(Λ.prod τ).map T := calc
    _ = (Λ.map Prod.swap).prod (τ.map id) := by rw [Measure.map_id]
    _ = _ := Measure.map_prod_map Λ τ measurable_swap measurable_id
  change (ρ.prod τ).map B'=(Λ.prod τ).map (raw B)
  calc
    _ = ((Λ.prod τ).map T).map B' := congrArg (fun μ=>μ.map B') hρ
    _ = (Λ.prod τ).map (B' ∘ T) := Measure.map_map hB' hT
    _ = _ := rfl

end
end ColdStartV13.VisitImpulseNativeStaticNamedRaw
#print axioms ColdStartV13.VisitImpulseNativeStaticNamedRaw.actual
