import ColdStartV13.VisitNativeObservedMoment
import ColdStartV13.VisitFixedGainFields
import ColdStartV13.VisitStationaryPairReaction
import ColdStartV13.VisitPairConvection
import ColdStartV13.VisitMaterialIntegralTransfer
namespace ColdStartV13.VisitGainIntegralFlux
open MeasureTheory Filter Set
open scoped Topology
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitFullArrayChart ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitFixedGainFields ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitStationaryPairReaction ColdStartV13.VisitEulerianFluxCancellation
open ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 850000

theorem combined (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E)
    (hC : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm)
    (g q : E→ℝ) (hg : RatioTwo g) (hq : RatioTwo q)
    (k : F→ℝ) (hk : ContDiff ℝ 2 k) (hkp : ∀ z,0<k z) (hSk : Jet (fderiv ℝ (Real.log ∘ k)))
    (Q : ℝ→E→L[ℝ]F) (u v : ℝ→E) (t : ℝ)
    (hQ : ContDiffAt ℝ 2 Q t) (hu : ContDiffAt ℝ 1 u t) (hv : ContDiffAt ℝ 1 v t)
    {K a : ℝ} (hK : 0≤K) (ha : 0<a)
    (hTail : ∀ᶠ s in 𝓝 t,∀ x,g x*k (Q s x)≤K*Real.exp (-a*‖x‖^2)) :
    let p₀ := source g k Q
    let p := observed C g k Q
    let μ := fun s=>(densityLaw m (p₀ s)).map C
    let L := logratio p q
    let f := slice L t
    ∀ (W : E→E) (_hW : Jet W) (_hD : Jet (div W)) (_hs : Jet (fderiv ℝ (Real.log ∘ slice p t)))
      (_hm : HasMoment (μ t)) (_hPDE : ∀ y,HasDerivAt (fun s=>Real.log (p (s,y)))
        (-div W y - fderiv ℝ (Real.log ∘ slice p t) y (W y)) t),
      let A := purePart f q W (u t) (deriv u t) (v t) (deriv v t)
      HasDerivAt (fun s=>∫ y,test L u v (s,y) ∂μ s)
        (∫ y,A y + bil f W (u t) (v t) y + bil f W (v t) (u t) y ∂μ t) t := by
  intro p₀ p μ L f W hW hD hs hm hPDE A
  let V := fun y=>conv (slice p t) (fun x=>test L u v (t,x)) W y
  let B := fun y=>A y + dir f (v t) y*reaction (slice p t) W (u t) y + dir f (u t) y*reaction (slice p t) W (v t) y
  let P := fun y=>A y + bil f W (u t) (v t) y + bil f W (v t) (u t) y
  let G := direct C g q k Q u v t
  have hx := positive_C2_density_of_chart m C hC.smooth hI (p₀ t) (hg.smooth.mul (hk.comp (Q t).contDiff))
    (fun x=>mul_pos (hg.pos x) (hkp _))
  have hLaw : μ t=densityLaw m (slice p t) := hx.1
  have hpos : ∀ z,0<p z := (regular m C hC.smooth hI g hg k hk hkp Q t hQ).1
  have hj := (regular m C hC.smooth hI g hg k hk hkp Q t hQ).2
  have hτ : HasMoment (densityLaw m (slice p t)) := hLaw ▸ hm
  let : IsFiniteMeasure (densityLaw m (slice p t)) := ColdStartV13.VisitNativeObservedMoment.finite_of_moment hτ
  have hp1 : ContDiff ℝ 1 (slice p t) := hx.2.1.of_le (by norm_num)
  have hc := ColdStartV13.VisitPairConvection.pair_cancel m (slice p t) q W hp1 (fun y=>hpos _) hq hs hW hτ (u t) (v t)
  have hV : Integrable V (μ t) ∧ (∫ y,V y ∂μ t)=0 := hLaw.symm ▸ hc
  have hA := integrated m (slice p t) q W hp1 (fun y=>hpos _) hq hs hW hD hτ (u t) (deriv u t) (v t) (deriv v t)
  have hB : Integrable B (μ t) ∧ Integrable P (μ t) ∧ (∫ y,B y ∂μ t) = ∫ y,P y ∂μ t := hLaw.symm ▸ hA
  have hE : HasDerivAt (fun s=>∫ y,test L u v (s,y) ∂μ s) (∫ x,G x ∂densityLaw m (p₀ t)) t :=
    VisitChartGainPairDCT.differentiates m C hC hi hI g q hg hq k hk hkp hSk Q u v t (hQ.of_le (by norm_num))
      hu hv hK ha hTail
  have hR (x : E) : G x=B (C x)-V (C x) := by
    have hT := local_formula p q u v t hpos hq.smooth hq.pos (fun z=>(hj z).2)
      (hu.differentiableAt one_ne_zero) (hv.differentiableAt one_ne_zero) W hW.smooth.differentiable_one
      hD.smooth.differentiable_one hPDE (C x)
    let j := |(fderiv ℝ C.symm (C x)).det|
    have hn := (det_inverse (C:=C.symm) (hI.differentiable (by norm_num)) (hC.smooth.differentiable (by norm_num)) (C x)).1
    have hchart (s : ℝ) : p (s,C x)=j*p₀ s x := by
      change j *p₀ s (C.symm (C x))=_
      rw [Equiv.symm_apply_apply]
    have hraw := raw_rate m C hC.smooth hI g q hg hq k hk hkp hSk Q u v t x
      (hQ.differentiableAt (by norm_num)) (hu.differentiableAt one_ne_zero) (hv.differentiableAt one_ne_zero)
    exact VisitMaterialIntegralTransfer.rate C p p₀ (test L u v) W B G t x j (abs_ne_zero.mpr hn)
      (mul_pos (hg.pos x) (hkp _)).ne' hchart hraw ((hj _).1.differentiableAt (by norm_num))
      hT.1 (hpos _) (hPDE _) hT.2
  have h := VisitMaterialIntegralTransfer.expectation C (densityLaw m (p₀ t)) _ G B V t hC.smooth.continuous.measurable hE hR
    hB.1 hV.1 hV.2
  exact h.congr_deriv hB.2.2
end
end ColdStartV13.VisitGainIntegralFlux
#print axioms ColdStartV13.VisitGainIntegralFlux.combined
