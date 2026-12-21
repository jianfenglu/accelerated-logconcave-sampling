import ColdStartV13.VisitStackAuxiliaryDisintegrate
import ColdStartV13.VisitStackAuxiliaryRawSourceCore
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitActualMixedArrayDensity
import ColdStartV13.ScheduledComparisonLaw

namespace ColdStartV13.VisitStackAuxiliaryRawConditioning
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitStackAuxiliaryRawSourceCore
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitSpareRead ColdStartV13.VisitController
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitActualPositionSourceLaw
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The actual tagged and attenuated native raw array has the same
conditional physical coefficient law used by the array score.
The earlier refreshed phase is first disintegrated, not re-chosen. -/
theorem actual {grid : ℕ} (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (H nw time : ℕ) (hgrid : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let G := stdGaussian X
    let T := fun (z : X×(Realization d×X))=>
      attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1
        (taggedArray tags z.2.1,z.2.2)
    let raw := fun u : (X×X)×(Realization d×X)=>(u.1.2,T (u.1.1,u.2))
    let γ := (baseMeasure d).prod G
    let m := ((Λ.map (Prod.swap : X×X→X×X)).prod γ).map raw
    ∀ F : X×ArraySpace (n+1) d→ℝ≥0∞, Measurable F →
      (∫⁻ z,F z ∂m)=∫⁻ x,∫⁻ y,F (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) Q β).fst ∂Λ.fst := by
  intro n tags η e β j a Q₁ Q G T raw γ m F hF
  have hT : Measurable T := by
    let S := fun z : X×(ArraySpace (n+1) d×X)=>
      attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1 z.2
    have hS : Measurable S := by unfold S attenuateSample replaceProjection;fun_prop
    let K : X×(Realization d×X)→X×(ArraySpace (n+1) d×X) :=
      fun z=>(z.1,taggedArray tags z.2.1,z.2.2)
    have hm₁ : Measurable (fun z : X×(Realization d×X)=>z.2.1) :=
      measurable_fst.comp measurable_snd
    have hm₂ : Measurable (fun z : X×(Realization d×X)=>z.2.2) :=
      measurable_snd.comp measurable_snd
    have hm₃ : Measurable (fun z : X×(Realization d×X)=>taggedArray tags z.2.1) :=
      (taggedArray_measurable (d:=d) tags).comp hm₁
    have hm₄ : Measurable (fun z : X×(Realization d×X)=>(taggedArray tags z.2.1,z.2.2)) :=
      hm₃.prodMk hm₂
    have hK : Measurable K := measurable_fst.prodMk hm₄
    rw [show T=S ∘ K from rfl]
    exact hS.comp hK
  let K : (X×X)×(Realization d×X)→X×(Realization d×X) := fun z=>(z.1.1,z.2)
  have hK₁ : Measurable (fun z : (X×X)×(Realization d×X)=>z.1.1) := measurable_fst.comp measurable_fst
  have hK : Measurable K := hK₁.prodMk measurable_snd
  have hR' : Measurable (fun z : (X×X)×(Realization d×X)=>z.1.2) := measurable_snd.comp measurable_fst
  have hR : Measurable raw := by
    change Measurable (fun z : (X×X)×(Realization d×X)=>(z.1.2,(T ∘ K) z))
    exact hR'.prodMk (hT.comp hK)
  have hm := VisitStackAuxiliaryDisintegrate.phase Λ γ T hT F hF
  dsimp only [m]
  have hSwap : (Λ.map (Prod.swap : X×X→X×X)).prod γ =
      (Λ.prod γ).map (Prod.map (Prod.swap : X×X→X×X) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map Λ γ measurable_swap measurable_id
  rw [hSwap,Measure.map_map hR (measurable_swap.prodMap measurable_id)]
  change (∫⁻ z,F z ∂(Λ.prod γ).map (fun z : (X×X)×(Realization d×X)=>(z.1.1,T (z.1.2,z.2))))=_
  rw [hm]
  apply lintegral_congr
  intro x
  let μ := Λ.condKernel x
  let C := T ∘ K
  have hC : Measurable C := hT.comp hK
  have hc := actual_conditioned μ x H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change ((μ.prod (Measure.dirac x)).prod γ).map C=(sourceRetainedJoint μ Q β).fst at hc
  rw [←hc]
  let Fx : ArraySpace (n+1) d→ℝ≥0∞ := fun y=>F (x,y)
  have hFx : Measurable Fx := hF.comp (measurable_const.prodMk measurable_id)
  let J := Fx ∘ C
  have hJ : Measurable J := hFx.comp hC
  change _=(∫⁻ y,Fx y ∂Measure.map C ((μ.prod (Measure.dirac x)).prod γ))
  have hPush : (∫⁻ y,Fx y ∂Measure.map C ((μ.prod (Measure.dirac x)).prod γ))=
      (∫⁻ z,J z ∂(μ.prod (Measure.dirac x)).prod γ) := lintegral_map hFx hC
  rw [hPush]
  let P := fun q : X×X=>∫⁻ w,F (x,T (q.1,w)) ∂γ
  have hP : Measurable P := hJ.lintegral_prod_right'
  change _=(∫⁻ z,J z ∂(μ.prod (Measure.dirac x)).prod γ)
  have hPr : (∫⁻ z,J z ∂(μ.prod (Measure.dirac x)).prod γ) = (∫⁻ q,P q ∂μ.prod (Measure.dirac x)) :=
    lintegral_prod J hJ.aemeasurable
  rw [hPr,lintegral_prod P hP.aemeasurable]
  apply lintegral_congr
  intro v
  change P (v,x)=(∫⁻ w,P (v,w) ∂Measure.dirac x)
  have hFix : Measurable (fun w : X=>P (v,w)) := hP.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_dirac' x hFix).symm

/-- The displayed source-law disintegration for exactly the manuscript
rawLaw (same phase, history, tags, p, and unmodified reduction). -/
theorem native {grid rows : ℕ} {q L : ℝ} (F : Frame rows q L X) (depth : ℕ)
    (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid)
    (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let n := (paddedRows grid H nw g₁ g₂).length
    let β := precisionGain p
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let Q := lift (d:=d) (observedColumn (spareCompletion η) (Fin.last n) β)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    ∀ J : X×ArraySpace (n+1) d→ℝ≥0∞, Measurable J →
      (∫⁻ z,J z ∂rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p)=
        ∫⁻ x,∫⁻ y,J (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) Q β).fst ∂Λ.fst := by
  intro Λ n β η Q J hJ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  exact actual Λ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp J hJ

end
end ColdStartV13.VisitStackAuxiliaryRawConditioning
#print axioms ColdStartV13.VisitStackAuxiliaryRawConditioning.actual

#print axioms ColdStartV13.VisitStackAuxiliaryRawConditioning.native
