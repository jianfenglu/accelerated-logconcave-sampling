import ColdStartV13.VisitInitialEntropyMean
import ColdStartV13.VisitActualRawSecond
import ColdStartV13.VisitInitialScheduledForceSmooth

namespace ColdStartV13.VisitInitialEntropyActualMean
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.VisitInitialEntropyMean
open ColdStartV13.VisitActualInitialTimePDE ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.VisitActualRawSecond ColdStartV13.VisitInitialScheduledForceSmooth
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

set_option maxHeartbeats 1100000 in
/-- All premises of the analytic tested mean are discharged by the actual
scheduled raw law and literal chart; no new moment or quantitative price. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hgrid := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let P := gibbs (scaledPotential U (Precision.a A K))
    let T := chartT F hgrid R
    ∃ f : State d (n+1)→ℝ, ∃ e : ℝ→(State d (n+1)≃State d (n+1)),
      RatioTwo f ∧ μ=densityLaw (vol d (n+1)) f ∧
      (∀t∈IntTime,∀y,e t y=T (t,y)) ∧
      ∀ t∈IntTime,
        let ρ := μ.map (e t)
        let L := fun y=>Real.log (obs (e t) f y / rdens P R t y)
        let V := fun y=>adv T (e t) t y-initVel (logDensity P (1-t^2)) R t y
        HasDerivAt (fun u=>∫ y,j P R T u y ∂μ) (∫ y,fderiv ℝ L y (V y) ∂ρ) t := by
  intro F hgrid n R μ P T
  let E := State d (n+1)
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  obtain ⟨e,_,_,he,_,_⟩ := actual_time_density_pde hA hK hdy hCut hk hSC hU hLip x₀ hmode
    depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  obtain ⟨f,hμ,hf⟩ := actual_native_raw_second_ratio F depth hξ history jstep
    H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0 : Fin (n+1)))
  have hC := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t : IntTime=>e t.val) (fun t=>he t.val t.property)
  have hForce := actual_force_rows hA hK hdy hCut hk hSC hU hLip x₀ hmode
  have hT : ContDiff ℝ 3 T := chart_smooth F hgrid hForce R
  have h₀ (y : E) : T (0,y)=y := by
    simp [T,chartT,replaceRow,initialMomentumAt,primitiveWeight]
  have hdet (u : ℝ) (hu : u∈Icc (0:ℝ) (1/2)) (y : E) : (jac T u y).det≠0 := by
    have hu' : 2*u∈Icc (0:ℝ) 1 := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    obtain ⟨D,hD,_,hDS,hDI⟩ := actual_initial_momentum_diffeomorphism_three
      (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*u) hu'
    let E' := rowEquiv R hR D
    have hx : (fun z=>T (u,z))=⇑E' := by
      funext z
      change (z.1,z.2+R (initialMomentumAt F hgrid ((2*u,z.1),R.adjoint z.2)-R.adjoint z.2))=
        (z.1,z.2+R (D z.1 (R.adjoint z.2)-R.adjoint z.2))
      rw [hD]
      rfl
    have hEf : ContDiff ℝ 3 E' := replaceRow_smooth_three R (fun x=>⇑(D x)) hDS
    have hEi : ContDiff ℝ 3 E'.symm := replaceRow_smooth_three R (fun x=>⇑(D x).symm) hDI
    rw [←jac_slice (hT.differentiable (by norm_num)),hx]
    exact (det_inverse (hEf.differentiable (by norm_num)) (hEi.differentiable (by norm_num)) y).1
  have hm : HasMoment (densityLaw (vol d (n+1)) f) := hμ ▸ actual_raw_moment F depth hξ history jstep
    H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  refine ⟨f,e,hf,hμ,he,?_⟩
  intro t ht
  rw [show μ=densityLaw (vol d (n+1)) f from hμ]
  exact tested_mean P R hR T hT h₀ hdet e he hC f hf hm t ht

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyActualMean
