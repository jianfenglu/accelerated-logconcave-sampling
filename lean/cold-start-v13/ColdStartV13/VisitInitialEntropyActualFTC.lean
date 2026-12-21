import ColdStartV13.VisitInitialEntropyMean
import ColdStartV13.VisitInitialEntropyEndpointFTC
import ColdStartV13.VisitActualRawSecond
import ColdStartV13.VisitInitialScheduledForceSmooth

namespace ColdStartV13.VisitInitialEntropyMeanFTC
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialReferencePrices
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitMovingChartControls ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitFamilyPoly ColdStartV13.VisitRelativePairUniform
open ColdStartV13.VisitNativeObservedMoment ColdStartV13.VisitFixedMomentDCT
open ColdStartV13.VisitMovingDensityScore ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitInitialEntropyIBP ColdStartV13.VisitInitialEntropyClosed
open ColdStartV13.VisitPricedGainFlux (tr)
open ColdStartV13.VisitInitialEntropyMean ColdStartV13.VisitInitialEntropyEndpointFTC
open ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
open scoped Topology
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- True endpoint expectation and physical relative-score integral.
The existing tested derivative is reused; its uniform integrability
comes from the actual existing moving-control family, not from an
extra score budget or any endpoint time derivative. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (T : ℝ×E→E) (hT : ContDiff ℝ 3 T) (h₀ : ∀y,T (0,y)=y)
    (hdet : ∀t∈Icc (0:ℝ) (1/2),∀y,(jac T t y).det≠0)
    (e : ℝ→E≃E) (he : ∀t∈IntTime,∀y,e t y=T (t,y))
    (hc : Controls (fun s : IntTime=>e s.val) (fun s=>vel T s.val))
    (f : E→ℝ) (hf : RatioTwo f) (hm : HasMoment (densityLaw (vol d n) f)) :
    let μ₀ := densityLaw (vol d n) f
    let B := fun s=>initVel (logDensity P (1-s^2)) R s
    let V := fun s y=>adv T (e s) s y-B s y
    let L := fun s y=>Real.log (obs (e s) f y/rdens P R s y)
    let K := fun s=>∫ y,fderiv ℝ (L s) y (V s y) ∂μ₀.map (e s)
    IntervalIntegrable K volume (0:ℝ) (1/2) ∧ (∫ y,j P R T (1/2) y ∂μ₀)=
      ∫ s in (0:ℝ)..(1/2),K s := by
  intro μ₀ B V L K
  let : IsFiniteMeasure μ₀ := finite_of_moment hm
  let G := fun s y=> -div (V s) y-fderiv ℝ (Real.log ∘ rdens P R s) y (V s y)
  let W := fun s y=>G s (T (s,y))
  let ee := fun i : IntTime=>e i.val
  let b := fun i : IntTime=>vel T i.val
  have hin (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s).symm := hc.invsm ⟨s,hs⟩
  have hv (s : ℝ) (hs : s∈IntTime) : 0<1-s^2 := positive (w ⟨s,hs⟩)
  have hd (s : ℝ) (hs : s∈IntTime) (y : E) :
      HasDerivAt (fun u=>j P R T u y) (W s y) s := by
    rw [show W s y = G s (e s y) from congrArg (G s) (he s hs y).symm]
    exact derivative P R hR T (hT.of_le (by norm_num)) s (hv s hs) (e s) (he s hs)
      ((hin s hs).of_le (by norm_num)) y
      ((velocity_C2 T hT s (e s) (hin s hs)).differentiable (by norm_num))
      ((ref_field_C2 P R s (hv s hs)).differentiable (by norm_num))
  obtain ⟨hF,_⟩ := fields P R hR ee b hc f hf
  have hJq : Family (fun i : IntTime=>fderiv ℝ (Real.log ∘ rdens P R i.val)) :=
    reindex (VisitInitialReferenceLogPrices.fields P R).1 w
  let trL : (E→L[ℝ]E)→L[ℝ]ℝ := tr
  have htr : Grows trL := grows_lip trL.lipschitzWith
  have hdiv : Family (fun i : IntTime=>div (V i.val)) := hF.dV.comp htr
  have hG : Family (fun i : IntTime=>G i.val) := (neg hdiv).sub (hJq.apply hF.relVel)
  have hC : Family (fun i : IntTime=>fun y=>T (i.val,y)) := by
    rw [show (fun i : IntTime=>fun y=>T (i.val,y))=(fun i=>⇑(ee i)) from
      funext (fun i=>(funext (he i.val i.property)).symm)]
    exact hc.growth.1
  have hW : Family (fun i : IntTime=>W i.val) := hG.pull hC
  have hJ₀ := time_zero P R T (hT.differentiable (by norm_num)) h₀
  have hC₀ := time_continuous P R T (hT.of_le (by norm_num)) hdet
  have hJs := fun s hs=>space_continuous P R T (hT.of_le (by norm_num)) hdet (t:=s) hs
  obtain ⟨c,hc₀,k,hGrowth⟩ := hW.bound
  let H := fun y : E=>c*(1+‖y‖)^k
  have hH (y : E) : 0≤H y := by dsimp [H];positivity
  have hPolyH : VisitNativePairAdjoints.Poly H := by
    refine ⟨c,hc₀,k,fun y=>?_⟩
    rw [Real.norm_of_nonneg (hH y)]
  have hHI : Integrable H μ₀ := poly_int hm hPolyH (by dsimp [H];fun_prop)
  have hBnd := closed_majorant (j P R T) W hJ₀ hC₀ hd H hH (fun s hs y=>hGrowth ⟨s,hs⟩ y)
  have hJF : Family (fun i : IntTime=>j P R T i.val) := ⟨H,hPolyH,fun i=>hBnd i.val (closed_mem i)⟩
  have hMean (s : ℝ) (hs : s∈IntTime) : HasDerivAt (fun r=>∫y,j P R T r y ∂μ₀) (K s) s :=
    tested_mean P R hR T hT h₀ hdet e he hc f hf hm s hs
  have hWc (s : ℝ) (hs : s∈IntTime) : Continuous (W s) := by
    have hV : ContDiff ℝ 2 (V s) := (velocity_C2 T hT s (e s) (hin s hs)).sub
      (ref_field_C2 P R s (hv s hs))
    have hq := reference_ratio P (hv s hs) (s • R.adjoint)
    have hLq : ContDiff ℝ 2 (Real.log ∘ rdens P R s) :=
      hq.smooth.log (fun y=>(hq.pos y).ne')
    have hdivC : Continuous (div (V s)) := trL.continuous.comp (hV.continuous_fderiv (by norm_num))
    have hGC : Continuous (G s) :=
      hdivC.neg.sub ((hLq.continuous_fderiv (by norm_num)).clm_apply hV.continuous)
    exact hGC.comp (hT.continuous.comp (continuous_const.prodMk continuous_id))
  have hKbound (s : ℝ) (hs : s∈IntTime) : ‖K s‖≤∫ y,H y ∂μ₀ := by
    have hfD := pair μ₀ hm s IntTime (isOpen_Ioo.mem_nhds hs) (j P R T) W
      (fun r hr=>hJs r (closed_mem ⟨r,hr⟩)) (hWc s hs).aestronglyMeasurable hJF hW hd
    rw [(hMean s hs).unique hfD]
    have hi := hHI.mono' (hWc s hs).aestronglyMeasurable
      (ae_of_all _ (fun y=>hGrowth ⟨s,hs⟩ y))
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hi.norm hHI (ae_of_all _ (fun y=>hGrowth ⟨s,hs⟩ y)))
  exact integrate μ₀ hm (j P R T) W K hJ₀ hC₀ hJs hd hW hMean _ hKbound

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyMeanFTC


namespace ColdStartV13.VisitInitialEntropyActualFTC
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
/-- The actual native initial entropy logarithmic defect equals the true
physical interior score-velocity integral at closed endpoint 1/2.
The unchanged original raw law and exact scheduled chart discharge all
endpoint and domination premises. -/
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
      let K₀ := fun t=>∫ y,
        fderiv ℝ (fun z=>Real.log (obs (e t) f z / rdens P R t z)) y
          (adv T (e t) t y-initVel (logDensity P (1-t^2)) R t y) ∂μ.map (e t)
      IntervalIntegrable K₀ volume (0:ℝ) (1/2) ∧
        (∫ y,j P R T (1/2) y ∂μ)=∫ t in (0:ℝ)..(1/2),K₀ t := by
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
  rw [show μ=densityLaw (vol d (n+1)) f from hμ]
  exact VisitInitialEntropyMeanFTC.actual P R hR T hT h₀ hdet e he hC f hf hm

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyActualFTC
