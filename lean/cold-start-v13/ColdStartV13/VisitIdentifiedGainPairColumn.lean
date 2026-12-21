import ColdStartV13.VisitIdentifiedGainFlux
import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitObservedPairIntegrable
import ColdStartV13.VisitGainIntegralFlux
import ColdStartV13.VisitActualUniformGainTail
namespace ColdStartV13.VisitIdentifiedGainPairColumn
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
/-- The actual expected-score angular pair formula: two original directions
can move. Original dynamics, genuine previous-refresh/padded law and
translated Gibbs reference, with no inserted DCT, moment, PDE, adjoint, or
score-jet assumptions. The fixed ancestral/endpoint chart has precisely the
native priced-three certificate. -/
theorem pair_column {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ z, 0<k z) ∧
    ∀ (H nw time : ℕ) (_hgrid : 1≤grid) (g₁ g₂ : ℝ)
      (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
      (ζ : ℝ→Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (t : ℝ)
      (_hz : ∀ᶠ s in 𝓝 t,∀ i,0≤ζ s i ∧ ζ s i≤1) (_hζ : ∀ i,ContDiffAt ℝ 2 (fun s=>ζ s i) t),
    let n := (paddedRows grid H nw g₁ g₂).length
    ∀ (C : State d (n+1) ≃ State d (n+1)) (_hC : PricedThird (⇑C))
      (_hi : Priced (⇑C.symm)) (_hI : ContDiff ℝ 3 C.symm)
      (prior : Measure (Space d)) [IsProbabilityMeasure prior] (r : ℝ) (_hr : 0<r)
      (D : ArraySpace (n+1) d→L[ℝ]Space d),
      let b := fun s=>col H nw g₁ g₂ (ζ s) p
      let db := fun i=>deriv (fun s=>b s i) t
      let W := push C (full k (b t) db)
      let M := fun s=>rawLaw F depth ξ history jstep H nw time g₁ g₂ paths (ζ s) p
      let f := fun s=>obs C (raw k (b s))
      let L := fun s y=>Real.log (f s y/ref prior r D y)
      let α := fun s=>coeff (paddedCoeff grid H nw g₁ g₂) (ζ s) p
      let Y := fun i : Fin d=>α t • Sdir n i
      let dY := fun i : Fin d=>deriv α t • Sdir n i
      (∀ s, (∀ i,0≤ζ s i ∧ ζ s i≤1) →
        M s = densityLaw (vol d (n+1)) (raw k (b s)) ∧ (M s).map C = densityLaw (vol d (n+1)) (f s)) ∧
      HasDerivAt (fun s=>∫ y,inner ℝ (VisitFiniteSparePair.U (L s) y) (Z (L s) (α s) y) ∂(M s).map C)
        (∫ y, ∑ i : Fin d,(purePart (L t) (ref prior r D) W (Xdir n i) 0 (Y i) (dY i) y +
           bil (L t) W (Xdir n i) (Y i) y + bil (L t) W (Y i) (Xdir n i) y) ∂(M t).map C) t := by
  obtain ⟨k,hk,hpk,Hk⟩ := VisitIdentifiedGainFlux.actual_flux (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,hk,hpk,?_⟩
  intro H nw time hg g₁ g₂ paths hpaths ζ t hz hζ n C hC hi hI prior _ r hr D b db W M f L α Y dY
  let zeroD := fun (_ : ℝ)=>(0 : State d (n+1))
  have cert := Hk H nw time hg g₁ g₂ paths hpaths ζ t hz hζ C hC hi hI prior r hr D zeroD zeroD
    contDiffAt_const contDiffAt_const
  refine ⟨cert.2.2.2,?_⟩
  let law := fun s=>(M s).map C
  let K := fun (i : Fin d) s y=>dir (L s) (Xdir n i) y*dir (L s) (α s • Sdir n i) y
  let G := fun (i : Fin d) y=>purePart (L t) (ref prior r D) W (Xdir n i) 0 (Y i) (dY i) y+
    bil (L t) W (Xdir n i) (Y i) y+bil (L t) W (Y i) (Xdir n i) y
  have hα : ContDiffAt ℝ 1 α t := (coeff_smooth _ (paddedCoeff_mass grid H nw hg g₁ g₂) ζ t (mem_of_mem_nhds hz) hζ hp).of_le (by norm_num)
  have h (i : Fin d) : HasDerivAt (fun s=>∫y,K i s y ∂law s) (∫ y,G i y ∂law t) t ∧
      Integrable (G i) (law t) ∧ ∀ᶠ s in 𝓝 t,Integrable (K i s) (law s) := by
    have hd : deriv (fun s=>α s • Sdir n i) t=dY i := ((hα.differentiableAt one_ne_zero).hasDerivAt.smul_const _).deriv
    have hx := Hk H nw time hg g₁ g₂ paths hpaths ζ t hz hζ C hC hi hI prior r hr D (fun _=>Xdir n i)
      (fun s=>α s • Sdir n i) contDiffAt_const (hα.smul contDiffAt_const)
    dsimp only at hx
    simp only [deriv_const',hd] at hx
    exact ⟨hx.1,hx.2.1,hx.2.2.1⟩
  have hh := sum_expect law K G t h
  have eq (s : ℝ) (y) : inner ℝ (VisitFiniteSparePair.U (L s) y) (Z (L s) (α s) y)=∑i,K i s y := pairing _ _ _
  simp_rw [eq]
  exact hh
end
end ColdStartV13.VisitIdentifiedGainPairColumn
#print axioms ColdStartV13.VisitIdentifiedGainPairColumn.pair_column
