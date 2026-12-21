import ColdStartV13.VisitImpulseNativeStaticFibreLaw
import ColdStartV13.VisitImpulseCompactObservedRaw

namespace ColdStartV13.VisitImpulseNativeStaticActualTape
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitController ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseCompactStaticSource
open ColdStartV13.VisitImpulseNativeStaticFibreLaw
open scoped ProbabilityTheory
noncomputable section
variable {d grid : ℕ}
local notation "X" => Space d

/-- The full actual tagged finite-precision static law disintegrates
at the old X into precisely the fresh-tape posterior Gaussian law
of the clock. All tags, the reduction and the spare are those in
the common physical source. -/
theorem actual (P : Measure (X×X)) [IsProbabilityMeasure P]
    (H nw time : ℕ) (hgrid : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let tags := actualMixedTags H time g₁ g₂ paths
    let e := spareCompletion η
    let j := Fin.last n
    let β := precisionGain p
    let a := spareGain e j β
    let Q := lift (d:=d) e
    let τ := (baseMeasure d).prod (stdGaussian X)
    let B := fun z : X×(Realization d×X)=>
      attenuateSample Q (lift (basis j)) a (√(1-a^2)) z.1 (taggedArray tags z.2.1,z.2.2)
    let K := fibre P.condKernel τ B
    (P.prod τ).map (raw B) = P.fst ⊗ₘ K ∧
    ∀ x,K x=(sourceRetainedJoint (P.condKernel x) (lift (observedColumn e j β)) β).fst := by
  intro n η tags e j β a Q τ B K
  let XG := Realization d×X
  have hB : Measurable B := by
    let f := fun z : X×(ArraySpace (n+1) d×X)=>
      attenuateSample Q (lift (basis j)) a (√(1-a^2)) z.1 z.2
    let g := fun z : X×XG=>(z.1,(taggedArray (d:=d) tags z.2.1,z.2.2))
    have hf : Measurable f := by unfold f attenuateSample replaceProjection; fun_prop
    have hg : Measurable g := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hf.comp hg
  refine ⟨VisitImpulseNativeStaticFibreLaw.actual P τ B hB,?_⟩
  intro x
  let μ := P.condKernel x
  let S : (X×X)×XG→X×XG := Prod.map Prod.fst id
  have hS : Measurable S := measurable_fst.prodMap measurable_id
  have hP : ((μ.prod (Measure.dirac x)).prod τ).map S = μ.prod τ := by
    symm
    calc
      μ.prod τ = ((μ.prod (Measure.dirac x)).map Prod.fst).prod (τ.map id) := by
        rw [Measure.map_id,measurePreserving_fst.map_eq]
      _ = _ := Measure.map_prod_map (μ.prod (Measure.dirac x)) τ measurable_fst measurable_id
  have hq := actual_conditioned (d:=d) μ x H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  dsimp only at hq
  change (((μ.prod (Measure.dirac x)).prod τ).map (B ∘ S)) = _ at hq
  rw [←Measure.map_map hB hS,hP] at hq
  dsimp only [K,fibre]
  rw [Kernel.map_apply _ hB,Kernel.prod_apply,Kernel.const_apply]
  exact hq

end
end ColdStartV13.VisitImpulseNativeStaticActualTape
#print axioms ColdStartV13.VisitImpulseNativeStaticActualTape.actual
