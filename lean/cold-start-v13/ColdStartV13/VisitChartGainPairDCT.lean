import ColdStartV13.VisitObservedGainReadSplit
import ColdStartV13.VisitGainLocalBounds
import ColdStartV13.VisitGainPairDCT
namespace ColdStartV13.VisitChartGainPairDCT
open MeasureTheory Filter Set
open scoped Topology
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitObservedGainReadSplit
open ColdStartV13.VisitGainReadEnvelope ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitTestedScorePrice ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitGainLocalBounds ColdStartV13.RelativeDeBruijn ColdStartV13.VisitNativePairAdjoints
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 900000
theorem differentiates (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E)
    (hC : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm)
    (g r : E→ℝ) (hg : RatioTwo g) (hr : RatioTwo r)
    (k : F→ℝ) (hk : ContDiff ℝ 2 k) (hkp : ∀ z,0<k z) (hSk : Jet (fderiv ℝ (Real.log ∘ k)))
    (Q : ℝ→E→L[ℝ]F) (u v : ℝ→E) (t : ℝ)
    (hQ : ContDiffAt ℝ 1 Q t) (hu : ContDiffAt ℝ 1 u t) (hv : ContDiffAt ℝ 1 v t)
    {K a : ℝ} (hK : 0≤K) (ha : 0<a)
    (hTail : ∀ᶠ s in 𝓝 t,∀ x,g x*k (Q s x)≤K*Real.exp (-a*‖x‖^2)) :
    let p := fun s (x : E)=>g x*k (Q s x)
    let L := fun s y => Real.log (obs C (p s) y/r y)
    let A := anchor C g r
    let P := inverseJet C
    let S := fderiv ℝ (Real.log ∘ k)
    let U := VisitGainReadEnvelope.read A P S (Q t) (u t)
    let V := VisitGainReadEnvelope.read A P S (Q t) (v t)
    let dU := readDot A P S (Q t) (deriv Q t) (u t) (deriv u t)
    let dV := readDot A P S (Q t) (deriv Q t) (v t) (deriv v t)
    HasDerivAt (fun s=>∫ y,dir (L s) (u s) y*dir (L s) (v s) y ∂(densityLaw m (p s)).map C)
      (∫ x,(U x*V x)*S (Q t x) (deriv Q t x) + (dU x*V x+U x*dV x) ∂densityLaw m (p t)) t := by
  intro p L A P S U V dU dV
  have hCD := hC.smooth.differentiable (by norm_num)
  have hID := hI.differentiable (by norm_num)
  have hkd := hk.differentiable (by norm_num)
  have hObs := positive_C2_density_of_chart m C hC.smooth hI g hg.smooth hg.pos
  have hbase := ((hObs.2.1.div hr.smooth (fun y=>(hr.pos y).ne')).log
    (fun y=>(div_pos (hObs.2.2 y) (hr.pos y)).ne'))
  have hAC : Continuous A := (hbase.fderiv_right (m:=1) (by norm_num)).continuous.comp hC.smooth.continuous
  have hPC : Continuous P := (hI.continuous_fderiv (by norm_num)).comp hC.smooth.continuous
  obtain ⟨hAP,hPP⟩ := fixed_prices m C hC hi hI g r hg hr
  obtain ⟨b,hb,h₁⟩ := local_bounds Q t hQ
  obtain ⟨c,hc,h₂⟩ := local_bounds u t hu
  obtain ⟨d,hd,h₃⟩ := local_bounds v t hv
  let B := b+c+d
  let D := {s | (∀ x,g x*k (Q s x)≤K*Real.exp (-a*‖x‖^2)) ∧
    (HasDerivAt Q (deriv Q s) s ∧ ‖Q s‖≤B ∧ ‖deriv Q s‖≤B) ∧
    (HasDerivAt u (deriv u s) s ∧ ‖u s‖≤B ∧ ‖deriv u s‖≤B) ∧
    (HasDerivAt v (deriv v s) s ∧ ‖v s‖≤B ∧ ‖deriv v s‖≤B)}
  have hD : D ∈ 𝓝 t := by
    filter_upwards [hTail,h₁,h₂,h₃] with s hs hQ' hu' hv'
    exact ⟨hs,⟨hQ'.1,hQ'.2.1.trans (by dsimp [B]; linarith),hQ'.2.2.trans (by dsimp [B]; linarith)⟩,
      ⟨hu'.1,hu'.2.1.trans (by dsimp [B]; linarith),hu'.2.2.trans (by dsimp [B]; linarith)⟩,
      ⟨hv'.1,hv'.2.1.trans (by dsimp [B]; linarith),hv'.2.2.trans (by dsimp [B]; linarith)⟩⟩
  have h := VisitGainPairDCT.differentiate m g k A P Q (deriv Q) u (deriv u) v (deriv v) t D hD
    hg.smooth.continuous (fun y=>(hg.pos y).le) hkd hkp hSk hAP hPP hAC hPC
    (fun _ h=>h.2.1.1) (fun _ h=>h.2.2.1.1) (fun _ h=>h.2.2.2.1) hK
    (show 0≤B by dsimp [B]; positivity) ha (fun _ h=>h.2.1.2) (fun _ h=>h.2.2.1.2)
    (fun _ h=>h.2.2.2.2) (fun _ h=>h.1)
  apply h.congr_of_eventuallyEq (Eventually.of_forall (fun s=>?_))
  have hpp : ∀ y,0<p s y := fun y=>mul_pos (hg.pos _) (hkp _)
  have hj := positive_C2_density_of_chart m C hC.smooth hI (p s) (hg.smooth.mul (hk.comp (Q s).contDiff)) hpp
  have hL : ContDiff ℝ 2 (L s) :=
    (hj.2.1.div hr.smooth (fun y=>(hr.pos y).ne')).log (fun y=>(div_pos (hj.2.2 y) (hr.pos y)).ne')
  rw [integral_map (f:=fun y=>dir (L s) (u s) y*dir (L s) (v s) y) (μ:=densityLaw m (p s)) hC.smooth.continuous.measurable.aemeasurable
    (((dir_C1 hL (u s)).continuous.mul (dir_C1 hL (v s)).continuous).aestronglyMeasurable)]
  apply integral_congr_ae
  apply ae_of_all; intro x
  change (fderiv ℝ (L s) (C x) (u s))*(fderiv ℝ (L s) (C x) (v s))=_
  exact congrArg₂ (·*·)
    (split C g r k (Q s) hID hObs.2.2 hr.pos hkd hkp (hbase.differentiable (by norm_num)) x (u s))
    (split C g r k (Q s) hID hObs.2.2 hr.pos hkd hkp (hbase.differentiable (by norm_num)) x (v s))
end
end ColdStartV13.VisitChartGainPairDCT
#print axioms ColdStartV13.VisitChartGainPairDCT.differentiates
