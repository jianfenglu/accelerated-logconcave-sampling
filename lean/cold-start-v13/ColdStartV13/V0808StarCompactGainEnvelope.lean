import ColdStartV13.VisitChartGainPairDCT
import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Uniform bound for the *actual* derivative of a transported Gaussian-weighted
score pairing. Compactness only bounds the finite-dimensional coefficient
paths and their derivatives, not the gain score or its expectation. -/
namespace ColdStartV13.V0808StarCompactGainEnvelope
open MeasureTheory Filter Set
open scoped Topology
open VisitStackPriceCalculus VisitStackThirdCalculus
open VisitObservedGainReadSplit VisitGainReadEnvelope VisitJetPolyPrice VisitDensityRatioCalculus
open VisitRawLogPrice VisitTestedScorePrice VisitNativePairAdjoints
open RelativeDeBruijn VisitGainPairDCT VisitFamilyPoly VisitChartContinuity
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "I" => Icc (0:ℝ) 1
set_option maxHeartbeats 900000

private theorem jets {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : ℝ→G) (hv : ∀ t∈I,ContDiffAt ℝ 1 v t) :
    ∃ b≥(0:ℝ),∀ t∈I, ‖v t‖≤b ∧ ‖deriv v t‖≤b := by
  have hc : ContinuousOn v I := fun t ht=>(hv t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv v) I := by
    intro t ht
    have hh : ContinuousAt (deriv v) t :=
      ((hv t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact hh.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  exact ⟨max 0 (max B D),le_max_left _ _,fun t ht=>
    ⟨(hB t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hD t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem actual (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E)
    (hC : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm)
    (g r : E→ℝ) (hg : RatioTwo g) (hr : RatioTwo r)
    (k : F→ℝ) (hk : ContDiff ℝ 2 k) (hkp : ∀ z,0<k z) (hSk : Jet (fderiv ℝ (Real.log ∘ k)))
    (Q : ℝ→E→L[ℝ]F) (u v : ℝ→E)
    (hQ : ∀t∈I,ContDiffAt ℝ 1 Q t) (hu : ∀t∈I,ContDiffAt ℝ 1 u t)
    (hv : ∀t∈I,ContDiffAt ℝ 1 v t)
    {K a : ℝ} (hK : 0≤K) (ha : 0<a)
    (hTail : ∀t∈I,∀ᶠ s in 𝓝 t,∀ x,g x*k (Q s x)≤K*Real.exp (-a*‖x‖^2)) :
    let p := fun t (x : E)=>g x*k (Q t x)
    let L := fun t y=>Real.log (obs C (p t) y/r y)
    let J := fun t=>∫ y,dir (L t) (u t) y*dir (L t) (v t) y ∂(densityLaw m (p t)).map C
    (∀ t∈I,DifferentiableAt ℝ J t) ∧ ∃ b : ℝ,∀t∈I,‖deriv J t‖≤b := by
  intro p L J
  let A := anchor C g r
  let P := inverseJet C
  let S := fderiv ℝ (Real.log ∘ k)
  let U := fun t=>VisitGainReadEnvelope.read A P S (Q t) (u t)
  let V := fun t=>VisitGainReadEnvelope.read A P S (Q t) (v t)
  let dU := fun t=>readDot A P S (Q t) (deriv Q t) (u t) (deriv u t)
  let dV := fun t=>readDot A P S (Q t) (deriv Q t) (v t) (deriv v t)
  let R := fun t x=>(U t x*V t x)*S (Q t x) (deriv Q t x)+(dU t x*V t x+U t x*dV t x)
  have hDer (t : ℝ) (ht : t∈I) : HasDerivAt J (∫ x,R t x ∂densityLaw m (p t)) t :=
    VisitChartGainPairDCT.differentiates m C hC hi hI g r hg hr k hk hkp hSk Q u v t
      (hQ t ht) (hu t ht) (hv t ht) hK ha (hTail t ht)
  refine ⟨fun t ht=>(hDer t ht).differentiableAt,?_⟩
  obtain ⟨b,hb,hb'⟩ := jets Q hQ
  obtain ⟨c,hc,hc'⟩ := jets u hu
  obtain ⟨d,hd,hd'⟩ := jets v hv
  let B := b+c+d
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨hA,hP⟩ := fixed_prices m C hC hi hI g r hg hr
  have env (w : ℝ→E) (hw : ∀t∈I,‖w t‖≤B ∧ ‖deriv w t‖≤B) :=
    uniform A P S (fun i : I=>Q i.1) (fun i : I=>deriv Q i.1)
      (fun i : I=>w i.1) (fun i : I=>deriv w i.1) hA hP hSk hB
      (fun i=>(hb' i.1 i.2).1.trans (by dsimp [B]; linarith))
      (fun i=>(hb' i.1 i.2).2.trans (by dsimp [B]; linarith))
      (fun i=>(hw i.1 i.2).1) (fun i=>(hw i.1 i.2).2)
  obtain ⟨hU,hdU,hG⟩ := env u (fun t ht=>
    ⟨(hc' t ht).1.trans (by dsimp [B]; linarith),(hc' t ht).2.trans (by dsimp [B]; linarith)⟩)
  obtain ⟨hV,hdV,_⟩ := env v (fun t ht=>
    ⟨(hd' t ht).1.trans (by dsimp [B]; linarith),(hd' t ht).2.trans (by dsimp [B]; linarith)⟩)
  have hR : Family (fun i : I=>R i.1) :=
    ((hU.mul hV).mul hG).add ((hdU.mul hV).add (hU.mul hdV))
  obtain ⟨M,hM,n,hDom⟩ := hR.bound
  let W := fun x : E=>(K*M)*(Real.exp (-a*‖x‖^2)*(1+‖x‖)^n)
  have hW : Integrable W m := (VisitGaussianHaarDominator.poly_gaussian_int m a ha n).const_mul _
  refine ⟨∫x,W x ∂m,?_⟩
  intro t ht
  rw [(hDer t ht).deriv, VisitNativeDensityIBP.integral_density m (p t) (R t)
    ((hg.smooth.continuous.mul (hk.continuous.comp (Q t).continuous)).measurable)
    (fun x=>mul_nonneg (hg.pos x).le (hkp _).le)]
  apply norm_integral_le_of_norm_le hW
  refine ae_of_all _ fun x=>?_
  rw [norm_mul,Real.norm_of_nonneg (show 0≤p t x from mul_nonneg (hg.pos x).le (hkp _).le)]
  calc
    _ ≤ (K*Real.exp (-a*‖x‖^2))*(M*(1+‖x‖)^n) :=
      mul_le_mul (Filter.Eventually.self_of_nhds (hTail t ht) x) (hDom ⟨t,ht⟩ x)
        (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [W]; ring
end
end ColdStartV13.V0808StarCompactGainEnvelope
#assert_standard_axioms ColdStartV13.V0808StarCompactGainEnvelope.actual
#print axioms ColdStartV13.V0808StarCompactGainEnvelope.actual
