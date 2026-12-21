import ColdStartV13.VisitActualTimeFluxPriced
import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitActualRawSecond
namespace ColdStartV13.VisitCertifiedTimePairColumn
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitActualRawSecond ColdStartV13.VisitActualTimeMaterialScore
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitFiniteSparePair
open Filter
open scoped Topology
open ColdStartV13.VisitNativeObservedMoment
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitTimeChartContinuity
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitController ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGrid ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitMovingRelativeNativeScore ColdStartV13.VisitCovectorPairTransport
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1300000
theorem pair_column {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ)
    (H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hgrid := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let T := chartT F hgrid R
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let ν := vol d (n+1)
    let I := Ioo (0:ℝ) (1/2)
    ∃ e : ℝ→(State d (n+1) ≃ State d (n+1)), ∃ f : State d (n+1)→ℝ,
      μ = densityLaw ν f ∧ RatioTwo f ∧ (∀ t∈I, ∀ z,e t z=T (t,z)) ∧
      (∀ t∈I, μ.map (fun z=>T (t,z)) = densityLaw ν (obs (e t) f)) ∧
      ∀ (t : ℝ) (_ht : t∈I),
        let P := gibbs (scaledPotential U (Precision.a A K))
        let L := fun a : ℝ×State d (n+1)=>Real.log (obs (e a.1) f a.2)-Real.log (rdens P R a.1 a.2)
        let B := initVel (logDensity P (1-t^2)) R t
        let W := fun z : State d (n+1)=>let y := (e t).symm z; ((0 : Space d),-R (fitted F hgrid t y.1 (R.adjoint y.2)))
        let V := fun z=>W z-B z
        let law := fun r=>μ.map (fun z=>T (r,z))
        let α := coeff (paddedCoeff (s*A) H nw g₁ g₂) ζ p
        HasDerivAt (fun r=>∫ y,inner ℝ (VisitFiniteSparePair.U (slice L r) y) (Z (slice L r) α y) ∂law r)
          (∫ y, ∑ i : Fin d,post (rdens P R t) (slice L t) B V (Xdir n i) 0 (α • Sdir n i) 0 y ∂law t) t := by
  intro F hgrid n R T μ ν I
  obtain ⟨e,f,hμ,hf,he,hh⟩ := VisitActualTimeFluxPriced.actual_flux hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hξ
    history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d) := lift_isometry _ (basis_unit (0 : Fin (n+1)))
  have hc := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hLaw (t : ℝ) (ht : t∈I) : μ.map (fun z=>T (t,z))=densityLaw ν (obs (e t) f) := by
    let : ν.IsAddHaarMeasure := by dsimp [ν,vol]; infer_instance
    change μ.map (fun z=>T (t,z))=_
    rw [show (fun z=>T (t,z))=⇑(e t) from (funext (he t ht)).symm]
    change rawLaw _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at hμ
    rw [show μ=densityLaw ν f from hμ]
    exact (positive_C2_density_of_chart ν (e t) (hc.sm ⟨t,ht⟩) (hc.invsm ⟨t,ht⟩) f hf.smooth hf.pos).1
  refine ⟨e,f,hμ,hf,he,hLaw,?_⟩
  intro t ht P L B W V law α
  let G := fun (i : Fin d) y=>post (rdens P R t) (slice L t) B V (Xdir n i) 0 (α • Sdir n i) 0 y
  let K := fun (i : Fin d) s y=>VisitNativePairAdjoints.dir (slice L s) (Xdir n i) y*
    VisitNativePairAdjoints.dir (slice L s) (α • Sdir n i) y
  have h (i : Fin d) : HasDerivAt (fun s=>∫y,K i s y ∂law s) (∫ y,G i y ∂law t) t ∧
      Integrable (G i) (law t) ∧ ∀ᶠ s in 𝓝 t,Integrable (K i s) (law s) := by
    have h := hh (fun _=>Xdir n i) (fun _=>α • Sdir n i) t ht contDiffAt_const contDiffAt_const
    dsimp only at h
    simp only [deriv_const'] at h
    exact h
  have h' := sum_expect law K G t h
  have eq (s : ℝ) (y) : inner ℝ (VisitFiniteSparePair.U (slice L s) y) (Z (slice L s) α y)=∑i,K i s y :=
    pairing _ _ _
  simp_rw [eq]
  exact h'
end
end ColdStartV13.VisitCertifiedTimePairColumn
#print axioms ColdStartV13.VisitCertifiedTimePairColumn.pair_column
