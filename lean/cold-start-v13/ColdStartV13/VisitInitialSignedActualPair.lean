import ColdStartV13.VisitCertifiedTimePairColumn
import ColdStartV13.VisitInitialPhysicalPairPreCap
import ColdStartV13.VisitInitialSignedOpenFTC
import ColdStartV13.VisitInitialScheduledForceSmooth

namespace ColdStartV13.VisitInitialSignedActualPair
open Set Filter Finset MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitCertifiedTimePairColumn ColdStartV13.VisitInitialPhysicalPairPreCap
open ColdStartV13.VisitInitialSignedOpenFTC ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialScheduledForceSmooth
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
open ColdStartV13.ExponentialSquareMoment
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Exact signed Fejér functional on the original finite-p C* and
its certified actual time derivative. The derivative's finiteness
is obtained from the original raw moment and tested material
family, with no endpoint surrogate score. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let T := chartT F hg R
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let P := gibbs (scaledPotential U (Precision.a A K))
    let α := coeff (paddedCoeff (s*A) H nw g₁ g₂) ζ p
    ∃ e : ℝ→M≃M,∃ f : M→ℝ,
      RatioTwo f ∧ μ=densityLaw (vol d (n+1)) f ∧
      (∀r∈IntTime,∀y,e r y=T (r,y)) ∧
      let L := fun y : ℝ×M=>Real.log (obs (e y.1) f y.2)-Real.log (rdens P R y.1 y.2)
      let B := fun r=>initVel (logDensity P (1-r^2)) R r
      let V := fun r y=>adv T (e r) r y-B r y
      let law := fun r=>μ.map (fun y=>T (r,y))
      let Pair := fun r=>∫ y,inner ℝ (VisitFiniteSparePair.U (slice L r) y) (Z (slice L r) α y) ∂law r
      let D := fun r=>∫ y,∑ i : Fin d,post (rdens P R r) (slice L r) (B r) (V r)
        (Xdir n i) 0 (α • Sdir n i) 0 y ∂law r
      (∀ r∈IntTime,HasDerivAt Pair (D r) r) ∧
      signedFejer (s*A) Pair=∫ r in (0:ℝ)..(1/2),(initialCDF (s*A) r-r)*D r := by
  intro F hg n M R T μ P α
  obtain ⟨e,f,hμ,hf,he,_,hPair⟩ := VisitCertifiedTimePairColumn.pair_column hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X:=lift_isometry _ (basis_unit (0:Fin (n+1)))
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  have hc := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hm := actual_raw_moment F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hμ' : μ=densityLaw (vol d (n+1)) f := hμ
  have hm' : HasMoment (densityLaw (vol d (n+1)) f) := hμ' ▸ hm
  have hForce := actual_force_rows hA hK hdy hCut hk hSC hU hLip x₀ hmode
  refine ⟨e,f,hf,hμ,he,?_⟩
  dsimp only
  let B := fun r=>initVel (logDensity P (1-r^2)) R r
  let V := fun r y=>adv T (e r) r y-B r y
  let L := fun y : ℝ×M=>Real.log (obs (e y.1) f y.2)-Real.log (rdens P R y.1 y.2)
  let law := fun r=>μ.map (fun y=>T (r,y))
  let Pair := fun r=>∫ y,inner ℝ (VisitFiniteSparePair.U (slice L r) y) (Z (slice L r) α y) ∂law r
  let Dᵢ := fun (i : Fin d) r=>post (rdens P R r) (slice L r) (B r) (V r)
    (Xdir n i) 0 (α • Sdir n i) 0
  let D := fun r=>∫ y,∑i : Fin d,Dᵢ i r y ∂law r
  have hDer (r : ℝ) (hr : r∈IntTime) : HasDerivAt Pair (D r) r := by
    have h := hPair r hr
    let W := fun y : M=>let x := (e r).symm y; ((0:X),-R (fitted F hg r x.1 (R.adjoint x.2)))
    have hVel : adv T (e r) r=W :=
      funext (fun y=>chart_velocity F hg hForce R r ((e r).symm y))
    have hV : V r=(fun y=>W y-B r y) := by
      funext y
      exact congrArg (fun a=>a-B r y) (congrFun hVel y)
    change HasDerivAt Pair (∫ y,∑ i : Fin d,
      post (rdens P R r) (slice L r) (B r) (fun y=>W y-B r y)
        (Xdir n i) 0 (α • Sdir n i) 0 y ∂law r) r at h
    simpa only [D,Dᵢ,hV] using h
  refine ⟨hDer,?_⟩
  have hCap (i : Fin d) := VisitInitialPhysicalPairPreCap.actual P R hR T e hc
    f hf hm' (Xdir n i) (α • Sdir n i)
  choose K₀ hK₀ using hCap
  let K₁ : NNReal := ⟨∑ i : Fin d,K₀ i,Finset.sum_nonneg (fun i _=>(hK₀ i).1)⟩
  have hb (r : ℝ) (hr : r∈IntTime) : ‖D r‖₊≤K₁ := by
    have hLaw : law r=(densityLaw (vol d (n+1)) f).map (e r) := by
      change μ.map (fun y=>T (r,y))=(densityLaw (vol d (n+1)) f).map (e r)
      rw [hμ',show (fun y=>T (r,y))=⇑(e r) from (funext (he r hr)).symm]
    have hI (i : Fin d) : Integrable (Dᵢ i r) (law r) := by
      rw [hLaw]
      exact ((hK₀ i).2 r hr).1
    have hB (i : Fin d) : ‖∫ y,Dᵢ i r y ∂law r‖≤K₀ i := by
      rw [hLaw]
      exact ((hK₀ i).2 r hr).2
    change ‖D r‖≤∑ i : Fin d,K₀ i
    change ‖∫ y,∑i : Fin d,Dᵢ i r y ∂law r‖≤_
    rw [integral_finsetSum _ (fun i _=>hI i)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>hB i))
  exact signed_bounded hg Pair D K₁ hDer hb

#print axioms actual
end
end ColdStartV13.VisitInitialSignedActualPair
