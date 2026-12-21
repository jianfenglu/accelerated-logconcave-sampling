import ColdStartV13.VisitIdentifiedGainPairColumn
import ColdStartV13.VisitActualFixedNativeThird
import ColdStartV13.VisitStackActualNativeThird
namespace ColdStartV13.VisitCertifiedPairColumn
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
def castChart {d m n : ℕ} (h : n=m) (C : State d m≃State d m) : State d n≃State d n := h.symm ▸ C
theorem cast_prices {d m n : ℕ} (h : n=m) (C : State d m≃State d m)
    (hc : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm) :
    PricedThird (⇑(castChart h C)) ∧ Priced (⇑(castChart h C).symm) ∧ ContDiff ℝ 3 (castChart h C).symm := by
  subst m; exact ⟨hc,hi,hI⟩
def AllGain {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth nw : ℕ)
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
      ∀ (prior : Measure (Space d)) [IsProbabilityMeasure prior] (r : ℝ) (_hr : 0<r) (D : ArraySpace (n+1) d→L[ℝ]Space d),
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
           bil (L t) W (Xdir n i) (Y i) y + bil (L t) W (Y i) (Xdir n i) y) ∂(M t).map C) t
theorem from_chart {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth nw : ℕ)
    (C : State d (dim grid depth nw)≃State d (dim grid depth nw)) (hg : 1≤grid)
    (hc : PricedThird ⇑C) (hi : Priced ⇑C.symm) (hI : ContDiff ℝ 3 C.symm) : AllGain F depth nw C := by
  intro ξ hξ history jstep p hp
  obtain ⟨k,hk,hpk,Hk⟩ := VisitIdentifiedGainPairColumn.pair_column (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,hk,hpk,?_⟩
  intro time g₁ g₂ paths hpaths ζ t hz hζ H n hN C₁ prior _ r hr D
  obtain ⟨hc',hi',hI'⟩ := cast_prices hN C hc hi hI
  exact Hk H nw time hg g₁ g₂ paths hpaths ζ t hz hζ C₁ hc' hi' hI' prior r hr D

theorem actual_ancestral {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i ∈ rootIndices (s*A)) (l : List (Clock (s*A)))
    (hn : l.length ≤ nw) (hd : l.length ≤ depth) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let r := slots depth nw i l hn
    let M := dim (s*A) depth nw
    ∃ C : (Space d × ArraySpace M d) ≃ (Space d × ArraySpace M d),
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (PricedThird C ∧ Priced C.symm) ∧
      (∀ y,(C y).1=y.1) ∧
      (∀ k, k ∉ r.rows → ∀ y, peek k (C y) = peek k y ∧ peek k (C.symm y) = peek k y) ∧
      (∀ y, peek (Fin.last (physicalCount (s*A) depth+nw)) (C y) =
        peek (Fin.last (physicalCount (s*A) depth+nw)) y) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d) y,
        C (write r y (rawTrace g₁ g₂ i z l)) = write r y (obsTrace F hp g₁ g₂ i z l hd)) ∧ AllGain F depth nw C := by
  intro F hp r M
  obtain ⟨C,hC,hI,hP,hPos,ho,hsp,hobs⟩ := VisitActualFixedNativeChart.actual_native_ancestral_chart_third_price hA hK hdy hCut hk hSC hU hLip x₀ hmode depth nw i hi l hn hd
  exact ⟨C,hC,hI,hP,hPos,ho,hsp,hobs,from_chart F depth nw C hp hP.1 hP.2 hI⟩

theorem actual_endpoint {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i ∈ rootIndices (s*A)) (j : Clock (s*A)) (l : List (Clock (s*A)))
    (hn : l.length+1 ≤ nw) (hd : l.length+1 ≤ depth) (u : UBox) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l (Nat.le_of_succ_le hd)
    let r := slots depth nw i (j::l) hn
    let M := dim (s*A) depth nw
    ∃ C : (Space d × ArraySpace M d) ≃ (Space d × ArraySpace M d),
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (PricedThird C ∧ Priced C.symm) ∧
      (∀ y,(C y).1=y.1) ∧
      (∀ k, k ∉ r.rows → ∀ y, peek k (C y) = peek k y ∧ peek k (C.symm y) = peek k y) ∧
      (∀ y, peek (Fin.last (physicalCount (s*A) depth+nw)) (C y) =
        peek (Fin.last (physicalCount (s*A) depth+nw)) y) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d) y,
        C (write r y (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)) =
          write r y (obsTrace F hp g₁ g₂ i z l (Nat.le_of_succ_le hd),actualLocalReadout F g₁ g₂ w u z)) ∧ AllGain F depth nw C := by
  intro F hp w r M
  obtain ⟨C,hC,hI,hP,hPos,ho,hsp,hobs⟩ := VisitActualFixedNativeChart.actual_native_endpoint_chart_third_price hA hK hdy hCut hk hSC hU hLip x₀ hmode depth nw i hi j l hn hd u
  exact ⟨C,hC,hI,hP,hPos,ho,hsp,hobs,from_chart F depth nw C hp hP.1 hP.2 hI⟩
end
end ColdStartV13.VisitCertifiedPairColumn
#print axioms ColdStartV13.VisitCertifiedPairColumn.actual_ancestral
#print axioms ColdStartV13.VisitCertifiedPairColumn.actual_endpoint
