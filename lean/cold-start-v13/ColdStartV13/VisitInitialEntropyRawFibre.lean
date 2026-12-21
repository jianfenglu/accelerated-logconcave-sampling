import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitImpulseCompactStaticSource

namespace ColdStartV13.VisitInitialEntropyRawFibre
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal
noncomputable section

/-- The root remembers the first phase coordinate. Swap in the literal
raw construction is undone before disintegrating the same phase law. -/
theorem swap_phase_test {X W Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace W] [MeasurableSpace Y]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (G : Measure W) [SFinite G]
    (F : (X×X)×W→Y) (hF : Measurable F) (T : Y→ℝ≥0∞) (hT : Measurable T) :
    (∫⁻ y,T y ∂((((Λ.map (Prod.swap : X×X→X×X)).prod G).map F)))=
      ∫⁻ x,∫⁻ v,∫⁻ w,T (F ((v,x),w)) ∂G ∂Λ.condKernel x ∂Λ.fst := by
  let R := T ∘ F
  have hm : Measurable R := hT.comp hF
  have hR : Measurable (fun z : X×X=>∫⁻ w,R (z,w) ∂G) := hm.lintegral_prod_right'
  have hg : Measurable (fun z : X×X=>∫⁻ w,R (z.swap,w) ∂G) := hR.comp measurable_swap
  calc
    _ = ∫⁻ z,R z ∂((Λ.map (Prod.swap : X×X→X×X)).prod G) := lintegral_map (f:=T) (g:=F) hT hF
    _ = ∫⁻ z,∫⁻ w,R (z,w) ∂G ∂Λ.map Prod.swap := lintegral_prod R hm.aemeasurable
    _ = ∫⁻ z,∫⁻ w,R (z.swap,w) ∂G ∂Λ := lintegral_map hR measurable_swap
    _ = _ := by
      nth_rw 1 [←Λ.disintegrate Λ.condKernel]
      exact Measure.lintegral_compProd hg

/-- The elementary attenuation is measurable before substituting the
large actual padded column and tag-dependent coefficients. -/
theorem attenuation_measurable {d n : ℕ} (Q₁ Q₂ : Space d→L[ℝ]ArraySpace n d) (a b : ℝ) :
    Measurable (fun v : Space d×(ArraySpace n d×Space d)=>
       attenuateSample Q₁ Q₂ a b v.1 v.2) := by
  unfold attenuateSample replaceProjection
  fun_prop

variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Exact conditional fibre rewrite for every measurable nonnegative
test on the original padded mixed finite-precision array; same tag
realization, same X, and the actual position conditional momentum. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid)
    (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p)
    (T : State d ((paddedRows grid H nw g₁ g₂).length+1)→ℝ≥0∞) (hT : Measurable T) :
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    (∫⁻ y,T y ∂μ)=∫⁻ x,∫⁻ y,T (x,y) ∂(sourceRetainedJoint (Λ.condKernel x)
      (lift (d:=d) b) (precisionGain p)).fst ∂Λ.fst := by
  intro μ Λ n η b
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let B := ArraySpace (n+1) d
  let W := Realization d×X
  let G : Measure W := (baseMeasure d).prod (stdGaussian X)
  let tags := actualMixedTags H time g₁ g₂ paths
  let β := precisionGain p
  let e := spareCompletion η
  let j := Fin.last n
  let a := spareGain e j β
  let R := fun z : (X×X)×W=>attenuateSample (lift (d:=d) e) (lift (basis j)) a (√(1-a^2))
    z.1.1 (taggedArray tags z.2.1,z.2.2)
  let C := fun z : (X×X)×W=>(z.1.2,R z)
  have hR : Measurable R := by
    let f : X×(B×X)→B := fun v=>
      attenuateSample (lift (d:=d) e) (lift (basis j)) a (√(1-a^2)) v.1 v.2
    let g : (X×X)×W→X×(B×X) := fun z=>(z.1.1,(taggedArray tags z.2.1,z.2.2))
    have hF : Measurable f := attenuation_measurable (lift (d:=d) e) (lift (basis j)) a (√(1-a^2))
    have hTags : Measurable (fun z : (X×X)×W=>taggedArray (d:=d) tags z.2.1) :=
      (taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)
    have hG : Measurable g := (measurable_fst.comp measurable_fst).prodMk
      (hTags.prodMk (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hF.comp hG
  have hC : Measurable C := (measurable_snd.comp measurable_fst).prodMk hR
  change (∫⁻ y,T y ∂((((Λ.map (Prod.swap : X×X→X×X)).prod G).map C)))=_
  rw [swap_phase_test Λ G C hC T hT]
  apply lintegral_congr
  intro x
  have hx := VisitImpulseCompactStaticSource.actual_conditioned (Λ.condKernel x) x H nw time hg
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change ((((Λ.condKernel x).prod (Measure.dirac x)).prod G).map R)=
    (sourceRetainedJoint (Λ.condKernel x) (lift (d:=d) b) β).fst at hx
  have hTx : Measurable (fun y : B=>T (x,y)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  rw [←hx,lintegral_map (f:=fun y : B=>T (x,y)) (g:=R) hTx hR]
  have hm : Measurable (fun z : (X×X)×W=>T (x,R z)) := hT.comp (measurable_const.prodMk hR)
  rw [lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro v
  rw [lintegral_dirac]

#print axioms attenuation_measurable
#print axioms swap_phase_test
#print axioms actual
end
end ColdStartV13.VisitInitialEntropyRawFibre
