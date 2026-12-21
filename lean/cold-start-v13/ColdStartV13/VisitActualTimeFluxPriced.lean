import ColdStartV13.VisitPhysicalTimeFluxPriced
import ColdStartV13.VisitActualRawSecond
namespace ColdStartV13.VisitActualTimeFluxPriced
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitActualRawSecond ColdStartV13.VisitActualTimeMaterialScore
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitEulerianDensityPair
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
theorem actual_flux {d A K s : ℕ} {κ : ℝ}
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
      ∀ (u v : ℝ→State d (n+1)) (t : ℝ) (_ht : t∈I) (_hu : ContDiffAt ℝ 1 u t) (_hv : ContDiffAt ℝ 1 v t),
        let P := gibbs (scaledPotential U (Precision.a A K))
        let L := fun a : ℝ×State d (n+1)=>Real.log (obs (e a.1) f a.2)-Real.log (rdens P R a.1 a.2)
        let B := initVel (logDensity P (1-t^2)) R t
        let W := fun z : State d (n+1)=>let y := (e t).symm z; ((0 : Space d),-R (fitted F hgrid t y.1 (R.adjoint y.2)))
        let V := fun z=>W z-B z
        let law := fun r=>μ.map (fun z=>T (r,z))
        HasDerivAt (fun r=>∫ z,test L u v (r,z) ∂law r)
          (∫ z,post (rdens P R t) (slice L t) B V (u t) (deriv u t) (v t) (deriv v t) z ∂law t) t ∧
        Integrable (post (rdens P R t) (slice L t) B V (u t) (deriv u t) (v t) (deriv v t)) (law t) ∧
        ∀ᶠ r in 𝓝 t,Integrable (fun z=>test L u v (r,z)) (law r) := by
  intro F hgrid n R T μ ν I
  have hD (r : ℝ) (hr : 0<r) : ContDiff ℝ 3 (F.force r) := by
    let V := scaledPotential U (Precision.a A K)
    let ff := meanForce (gibbs V) V
    have hC : ContDiffOn ℝ 3 (Function.uncurry ff) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) :=
      actual_meanForce_joint_smooth hk (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)) hU hSC hLip x₀ hmode 3
    have he : F.force = ff := by
      unfold F posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = c
      rcases c with ⟨_,_,_,_,_,_,_⟩
      rfl
    rw [he,← contDiffOn_univ]
    let g : Space d → ℝ × Space d := fun y => (r,y)
    have hg : ContDiff ℝ 3 g := contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) := fun _ _ => ⟨hr,mem_univ _⟩
    change ContDiffOn ℝ 3 ((Function.uncurry ff) ∘ g) univ
    exact hC.comp hg.contDiffOn hmaps
  have hforce := fun i : Clock (s*A) => hD _ (rootRadius_bounds (s*A) i).1
  have hT : ContDiff ℝ 3 T := chart_smooth F hgrid hforce R
  have hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ (Space d) := lift_isometry _ (basis_unit (0 : Fin (n+1)))

  obtain ⟨e,_,_,he,_⟩ := actual_time_material_score hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hξ
    history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  obtain ⟨f,hlaw,hf⟩ := actual_native_raw_second_ratio F depth hξ history jstep H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hc := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hm := actual_raw_moment F depth hξ history jstep H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  refine ⟨e,f,hlaw,hf,he,?_⟩
  intro u v t ht hu hv P L B W V law
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  have hm' := hlaw ▸ hm
  have hh := VisitPhysicalTimeFluxPriced.flux R hR P T hT e he hc f hf hm' u v t ht hu hv
  dsimp only at hh
  have hW : adv T (e t) t = W := funext (fun z=>chart_velocity F hgrid hforce R t ((e t).symm z))
  have heq : law=(fun r=>(densityLaw ν f).map (fun z=>T (r,z))) := funext (fun r=>congrArg (fun m=>Measure.map (fun z=>T (r,z)) m) hlaw)
  rw [heq]
  rw [hW] at hh
  exact hh
end
end ColdStartV13.VisitActualTimeFluxPriced
#print axioms ColdStartV13.VisitActualTimeFluxPriced.actual_flux
