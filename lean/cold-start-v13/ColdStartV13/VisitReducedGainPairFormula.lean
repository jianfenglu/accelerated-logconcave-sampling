import ColdStartV13.VisitActualSpareTranslation
import ColdStartV13.VisitGainPureCancellation
namespace ColdStartV13.VisitReducedGainPairFormula
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitNativeGainReadJet
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitMovingGainMoment
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitActualArrayEnvelope
open scoped ENNReal


open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualGainDerivative
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
noncomputable section
set_option maxHeartbeats 1000000

open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitPricedObservedScore
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitActualRawSecond ColdStartV13.VisitRawScoreGainVelocity
open ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitGainDivergenceCancellation ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment


open ColdStartV13.VisitFiniteSparePair
open Filter Set
open scoped Topology
open ColdStartV13.VisitActualUniformGainTail ColdStartV13.VisitGainOperatorJet
open ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitFixedGainFields
open ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitEulerianDensityPair
set_option maxHeartbeats 2200000

open ColdStartV13.VisitActualNativeAncestralChart ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonPhysicalDraws ColdStartV13.Precision
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitCertifiedPairColumn ColdStartV13.VisitGainPureCancellation ColdStartV13.VisitTranslatedReferenceHessian
open ColdStartV13.VisitGainSpareScalar ColdStartV13.GaussianSobolev
def ReducedGain {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth nw : ℕ)
    (C₀ : State d (dim grid depth nw)≃State d (dim grid depth nw)) : Prop :=
    ∀ {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep : ℕ) {p : ℝ} (_hp : 10≤p),
    ∃ k : Joint (Space d)→ℝ,ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧
    ∀ (time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (_hpaths : Function.Injective paths)
      (ζ : ℝ→Fin (paddedRows grid (depth+1) nw g₁ g₂).length→ℝ) (t : ℝ)
      (_hz : ∀ᶠ s in 𝓝 t,∀i,0≤ζ s i ∧ ζ s i≤1) (_hζ : ∀i,ContDiffAt ℝ 2 (fun s=>ζ s i) t),
      let H := depth+1
      let n := (paddedRows grid H nw g₁ g₂).length
      let hN := congrArg (·+1) (paddedRows_length grid H nw g₁ g₂)
      let C := castChart hN C₀
      ∀ (prior : Measure (Space d)) [IsProbabilityMeasure prior] (r : ℝ) (_hr : 0<r) (D : ArraySpace (n+1) d→L[ℝ]Space d) (_hD : ∀v,D (atom (Fin.last n) v).2=0),
      let b := fun s=>col H nw g₁ g₂ (ζ s) p
      let db := fun i=>deriv (fun s=>b s i) t
      let W := push C (full k (b t) db)
      let M := fun s=>rawLaw F depth ξ history jstep H nw time g₁ g₂ paths (ζ s) p
      let f := fun s=>obs C (raw k (b s))
      let L := fun s y=>Real.log (f s y/ref prior r D y)
      let α := fun s=>coeff (paddedCoeff grid H nw g₁ g₂) (ζ s) p
      let Y := fun i : Fin d=>α t • Sdir n i
      (∀ s, (∀ i,0≤ζ s i ∧ ζ s i≤1) →
        M s = densityLaw (vol d (n+1)) (raw k (b s)) ∧ (M s).map C = densityLaw (vol d (n+1)) (f s)) ∧
      HasDerivAt (fun s=>∫ y,inner ℝ (VisitFiniteSparePair.U (L s) y) (Z (L s) (α s) y) ∂(M s).map C)
        (∫ y, ∑ i : Fin d,(dir (L t) (Y i) y * hess prior r (center D y) (basisDir i) (D (W y).2) +
           bil (L t) W (Xdir n i) (Y i) y + bil (L t) W (Y i) (Xdir n i) y) ∂(M t).map C) t
theorem reduce {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth nw : ℕ)
    (C₀ : State d (dim grid depth nw)≃State d (dim grid depth nw)) (hg : 1≤grid)
    (hC : ContDiff ℝ 3 C₀) (hi : ContDiff ℝ 3 C₀.symm)
    (hX : ∀x,(C₀ x).1=x.1) (hS : ∀x,peek (Fin.last (physicalCount grid depth+nw)) (C₀ x)=peek (Fin.last (physicalCount grid depth+nw)) x)
    (hSh : ∀x v,C₀ (x+atom (Fin.last (physicalCount grid depth+nw)) v)=C₀ x+atom (Fin.last (physicalCount grid depth+nw)) v)
    (H : AllGain F depth nw C₀) : ReducedGain F depth nw C₀ := by
  intro ξ hξ history jstep p hp
  obtain ⟨k,hk,hpk,Hk⟩ := H hξ history jstep hp
  refine ⟨k,hk,hpk,?_⟩
  intro time g₁ g₂ paths hpaths ζ t hz hζ H n hN C prior _ r hr D hD b db W M f L α Y
  have hb := VisitGainSpareScalar.cancellation (paddedCoeff grid H nw g₁ g₂)
    (paddedCoeff_mass grid H nw hg g₁ g₂) ζ t hz hζ hp
  have hcancel : deriv α t*b t (Fin.last n)+α t*db (Fin.last n)=0 := hb
  have hdim : n=physicalCount grid depth+nw := Nat.succ.inj hN
  have hchart : ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧ (∀x,(C x).1=x.1) ∧
      (∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x) ∧
      (∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w) := by
    dsimp only [C]
    have hAux {m : ℕ} (hne : m=physicalCount grid depth+nw)
        (hr : m+1=dim grid depth nw) :
        let C := castChart hr C₀
        ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧ (∀x,(C x).1=x.1) ∧
          (∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x) ∧
          (∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w) := by
      subst m; exact ⟨hC,hi,hX,hS,hSh⟩
    exact hAux hdim hN
  have HH := Hk time g₁ g₂ paths hpaths ζ t hz hζ prior r hr D
  refine ⟨HH.1,HH.2.congr_deriv ?_⟩
  apply integral_congr_ae
  apply ae_of_all
  intro y
  apply Finset.sum_congr rfl
  intro i _
  have hc := point prior hr D k hk hpk (b t) db C hchart.1 hchart.2.1 (Fin.last n)
    hD hchart.2.2.2.1 hchart.2.2.2.2 hchart.2.2.1 hcancel (C.symm y) (basisDir i)
  dsimp only at hc
  rw [C.apply_symm_apply] at hc
  change purePart (L t) (ref prior r D) W (Xdir n i) 0 (Y i) (deriv α t • Sdir n i) y=_ at hc
  change purePart (L t) (ref prior r D) W (Xdir n i) 0 (Y i) (deriv α t • Sdir n i) y +
    bil (L t) W (Xdir n i) (Y i) y + bil (L t) W (Y i) (Xdir n i) y=_
  rw [hc]
  rfl
end
end ColdStartV13.VisitReducedGainPairFormula
#print axioms ColdStartV13.VisitReducedGainPairFormula.reduce
