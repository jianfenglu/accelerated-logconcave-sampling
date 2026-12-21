import ColdStartV13.VisitTerminalUnitSource
import ColdStartV13.VisitNativeAncestralDensity
namespace ColdStartV13.VisitTerminalUnitTaggedDensity
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource
noncomputable section
set_option maxHeartbeats 1100000
def inputLaw {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) :
    Measure (State d ((paddedRows grid H nw g₁ g₂).length+1)) :=
  let Q := lift (d:=d) (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
  let tags := actualMixedTags H time g₁ g₂ paths
  ((phaseLaw F depth ξ history (jstep+1)).prod (baseMeasure d)).map
    (fun z=>(z.1.1,replaceProjection Q z.1.2 (taggedArray tags z.2)))
/-- Physical β=1, before adding G0 or G. The true refreshed-history momentum is
inserted in the full mixed tagged array, including all padded fresh W rows. Its law
has positive C² ambient density, without taking a singular limit from finite p. -/
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) :
    let n := (paddedRows grid H nw g₁ g₂).length+1
    let μ := inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ
    ∃ f : State d n→ℝ, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ ∀x,0<f x := by
  intro n μ
  let ν := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let tags := actualMixedTags H time g₁ g₂ paths
  let Q := lift (d:=d) (spareCompletion η)
  let T : State d n→L[ℝ]Joint (Space d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  obtain ⟨f,hP,hC,hpos,_⟩ := literal_phase F depth hξ history jstep
  let k := fun x=>f (T x)/stdDensity (T x)
  have hkC : ContDiff ℝ 2 k := (hC.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff)
    (fun x=>(stdDensity_pos _).ne')
  have hkp (x : State d n) : 0<k x := div_pos (hpos _) (stdDensity_pos _)
  have hs := taggedArray_standard (d:=d) tags (actualMixedTags_injective H time g₁ g₂ paths hi)
  have hQ := reduced_complement_complete (d:=d) _ _ (paddedCoeff_mass _ _ _ hg _ _) hζ₀ hζ₁
  have h := unit_law ν (baseMeasure d) (taggedArray tags) (taggedArray_measurable tags)
    hs Q hQ f hC hP
  obtain ⟨H,H₂,Hpos⟩ := fixed_ambient_density k hkC hkp
  exact ⟨_,h.trans H,H₂,Hpos⟩
end
end ColdStartV13.VisitTerminalUnitTaggedDensity
#print axioms ColdStartV13.VisitTerminalUnitTaggedDensity.actual
