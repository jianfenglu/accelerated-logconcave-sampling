import ColdStartV13.VisitUniformPathExpectation
import ColdStartV13.VisitInitialPhysicalFields
import ColdStartV13.VisitPathRelativePre
import ColdStartV13.VisitNativeObservedMoment
import ColdStartV13.VisitObservedPairIntegrable
namespace ColdStartV13.VisitPhysicalTimeFluxPriced
open Set MeasureTheory Filter
open scoped Topology
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls ColdStartV13.VisitInitialReferencePrices
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitMovingDensityScore ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitMovingPairMaterial
open ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice ColdStartV13.VisitTestedScorePrice
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1600000
theorem flux {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d))
    (P : Measure (Space d)) [IsProbabilityMeasure P] (F : ℝ×State d n→State d n) (hF : ContDiff ℝ 3 F)
    (e : ℝ→State d n≃State d n) (he : ∀ t∈IntTime,∀z,e t z=F (t,z))
    (hc : Controls (fun s : IntTime=>e s.val) (fun s=>vel F s.val))
    (f : State d n→ℝ) (hp : RatioTwo f) (hm : HasMoment (densityLaw (vol d n) f))
    (u v : ℝ→State d n) (t : ℝ) (ht : t∈IntTime) (hu : ContDiffAt ℝ 1 u t) (hv : ContDiffAt ℝ 1 v t) :
    let C := fun s (x : State d n)=>F (s,x)
    let p := fun s=>obs (e s) f
    let q := rdens P R
    let L := fun z : ℝ×State d n=>Real.log (p z.1 z.2)-Real.log (q z.1 z.2)
    let B := initVel (logDensity P (1-t^2)) R t
    let V := fun x=>adv F (e t) t x-B x
    let μ := fun s=>(densityLaw (vol d n) f).map (C s)
    HasDerivAt (fun s=>∫ x,test L u v (s,x) ∂μ s)
      (∫ x,post (q t) (slice L t) B V (u t) (deriv u t) (v t) (deriv v t) x ∂μ t) t ∧
      Integrable (post (q t) (slice L t) B V (u t) (deriv u t) (v t) (deriv v t)) (μ t) ∧
      ∀ᶠ s in 𝓝 t, Integrable (fun x=>test L u v (s,x)) (μ s) := by
  intro C p q L B V μ
  let S := State d n
  let m := vol d n
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  let μ₀ := densityLaw m f
  let : IsFiniteMeasure μ₀ := VisitNativeObservedMoment.finite_of_moment hm
  let β := fun s=>initVel (logDensity P (1-s^2)) R s
  let vv := fun s (x : S)=>adv F (e s) s x-β s x
  let ee := fun i : IntTime=> e i.val
  let b := fun i : IntTime=>vel F i.val
  have hsm (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s) := hc.sm ⟨s,hs⟩
  have hin (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s).symm := hc.invsm ⟨s,hs⟩
  have hEq (s : ℝ) (hs : s∈IntTime) : ⇑(e s)=C s := funext (he s hs)
  have hpos (s : ℝ) (hs : s∈IntTime) := positive (w ⟨s,hs⟩)
  obtain ⟨hLaw,hReg,_⟩ := moving_density_score m F hF e IntTime isOpen_Ioo he hsm hin f hp.smooth hp.pos
  have hqq (s : ℝ) (hs : s∈IntTime) : RatioTwo (q s) := reference_ratio P (hpos s hs) (s • R.adjoint)
  have hrel (s : ℝ) (hs : s∈IntTime) (x : S) : ContDiffAt ℝ 2 L (s,x) :=
    ((hReg s hs x).1.log (hReg s hs x).2.1.ne').sub (ref_log_smooth P R s (hpos s hs) x)
  obtain ⟨hfam,hJets⟩ := fields P R hR ee b hc f hp
  have hprice := hc.price ⟨t,ht⟩
  have hObs := priced_observed_score (e t) hprice.1 hprice.2 (hin t ht) f (hp.smooth.differentiable (by norm_num)) hp.pos (ratio_jet hp)
  have hden : μ t=densityLaw m (p t) := by change μ₀.map (C t)=_; rw [← hEq t ht]; exact hLaw t ht
  obtain ⟨Kl,hKl⟩ := hc.bilip
  have hm' : HasMoment (μ t) := by
    change HasMoment (μ₀.map (C t)); rw [← hEq t ht]; exact map_lipschitz (hKl ⟨t,ht⟩).1 hm
  have hM := hden ▸ hm'
  let : IsFiniteMeasure (densityLaw m (p t)) := VisitNativeObservedMoment.finite_of_moment hM
  have hip (x : S) : 0<p t x := (hReg t ht x).2.1
  have hp1 : ContDiff ℝ 1 (p t) :=
    (VisitFullArrayChart.positive_C2_density_of_chart m (e t) (hsm t ht) (hin t ht) f hp.smooth hp.pos).2.1.of_le (by norm_num)
  have heL : (fun x=>Real.log (p t x / q t x)) = slice L t := by
    funext x; exact Real.log_div (hip x).ne' ((hqq t ht).pos x).ne'
  have ha := transfer m (p t) (q t) B V hp1 hip (hqq t ht) hObs (hJets ⟨t,ht⟩).1 (hJets ⟨t,ht⟩).2.1
    (hJets ⟨t,ht⟩).2.2 hM (u t) (deriv u t) (v t) (deriv v t)
  dsimp only at ha; rw [heL,← hden] at ha
  have htest : ∀ᶠ s in 𝓝 t,Integrable (fun x=>test L u v (s,x)) (μ s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
    have hs : s∈IntTime := hs'
    have H := hc.price ⟨s,hs⟩
    have hh := VisitObservedPairIntegrable.score_pair m (e s) H.1 H.2 (hin s hs) f (q s) hp (hqq s hs) hm (u s) (v s)
    have eq : (fun x=>Real.log (p s x/q s x))=slice L s := funext (fun x=>Real.log_div (hReg s hs x).2.1.ne' ((hqq s hs).pos x).ne')
    change Integrable (fun x=>VisitNativePairAdjoints.dir (fun y=>Real.log (p s y/q s y)) (u s) x*
      VisitNativePairAdjoints.dir (fun y=>Real.log (p s y/q s y)) (v s) x) (μ₀.map (e s)) at hh
    rw [eq,hEq s hs] at hh; exact hh
  refine ⟨?_,ha.2.1,htest⟩
  apply HasDerivAt.congr_deriv _ ha.2.2
  apply VisitUniformPathExpectation.expect μ₀ hm IntTime isOpen_Ioo C p q L β vv u v t ht hu hv
  · have eq : (fun i : IntTime=>C i.val)=fun i=>⇑(ee i) := funext (fun i=>(hEq _ i.property).symm)
    rw [eq]; exact hc.growth.1
  · intro s hs; exact (hEq s hs) ▸ (hsm s hs).continuous
  · exact hfam
  · intro s hs
    let l := slice L s
    have hls : ContDiff ℝ 2 l := contDiff_iff_contDiffAt.mpr (fun x=>(hrel s hs x).comp x (contDiffAt_const.prodMk contDiffAt_id))
    have hll := hls.continuous_fderiv (by norm_num)
    have huC : Continuous (fun _ : S=>u s) := continuous_const
    have hvC : Continuous (fun _ : S=>v s) := continuous_const
    exact (hll.clm_apply huC).mul (hll.clm_apply hvC)
  · exact ha.1
  · intro s hs hu' hv' z
    let y := fun a=>C a z
    have hy : HasDerivAt y (vel F s z) s := ((hF.differentiable (by norm_num) (s,z)).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
    apply VisitPathRelativePre.local_pre L (p s) (q s) (β s) (vv s) u v y s (vel F s z) hy (hrel s hs _) ((hqq s hs).smooth.log (fun x=>((hqq s hs).pos x).ne')) hu' hv'
    intro a
    exact time_score F hF e IntTime isOpen_Ioo he hsm hin f hp.smooth hp.pos P R hR s hs (hpos s hs) z a
end
end ColdStartV13.VisitPhysicalTimeFluxPriced
#print axioms ColdStartV13.VisitPhysicalTimeFluxPriced.flux
