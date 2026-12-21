import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0808GainStarNativeWindow
import ColdStartV13.V0808GainStarPhysicalBills
import ColdStartV13.V0808GainStarB2Finite
import ColdStartV13.V0808GainStarUpperPositionTail
import ColdStartV13.V0808GainStarNativeB2Tail
import ColdStartV13.V0808GainStarChargeScalarsSlack
import ColdStartV13.V0808StarCompactGainRateBorel
import ColdStartV13.V0808GainStarSharpUpper
import ColdStartV13.V0808GainStarHeldWitness
import ColdStartV13.V0808GainStarPairedMarkPrice
import ColdStartV13.V0808GainIntegratedSignedOuter
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.VisitPostChartClockRank

/-! Native window with the exact sampled upper charge, same precision and same upper law as the two held marks. -/
namespace ColdStartV13.V0808GainStarWindowData
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open V0808UniformGainColumn (scaledReduction)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainRateBorel (domain)
open V0808PaidGainHessian (prior)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open VisitGeneralMixedNormalize (price)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808OldPositionFisher (potential)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open VisitTerminalNativeTail (Kex)
open V0808GainIntegratedSignedOuter (WindowData)
open VisitMatrixEntropyEndpoints (dimension)
open private geom from ColdStartV13.V0808GainStarHeldWitness
open scoped ContDiff ENNReal BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "r" => (1-(1/2:ℝ)^2)
local notation "T" => ℝ×ℝ

open V0808StarCompactGainDerivative (signedRate)
open V0808GainUniformPhysicalTangent (uniform)
open V0808GainStarPairedMarkPrice (energy)
open V0808GainStarUpperPositionPrice (charge)
open V0808GainStarCovariance (covariance)
open V0808GainNativeWindowB2Charge (window)
open VisitPrecisionAverage (endPoint)
open V0808GainStarChargeScalars (terminal)

private theorem real_integral (μ : Measure ℝ) (f : ℝ→ℝ≥0∞)
    (mf : Measurable f) (hf : ∀ᵐp ∂μ,f p≠⊤) {B : ℝ≥0∞} (hB : B≠⊤)
    (hp : (∫⁻p,f p ∂μ)≤2*B) :
    Integrable (fun p=> (f p).toReal) μ ∧
      (∫p,(f p).toReal ∂μ)≤2*B.toReal := by
  have hReal (p : ℝ) : 0≤(f p).toReal := ENNReal.toReal_nonneg
  have he : (∫⁻p,ENNReal.ofReal (f p).toReal ∂μ)=∫⁻p,f p ∂μ :=
    lintegral_congr_ae (hf.mono (fun p hp=>ENNReal.ofReal_toReal hp))
  have hI : Integrable (fun p=>(f p).toReal) μ :=
    ⟨(ENNReal.measurable_toReal.comp mf).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hReal)).2
        (he.trans_lt (hp.trans_lt (lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top (by norm_num) hB))))⟩
  refine ⟨hI,?_⟩
  have hP := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hB) hp
  rw [←he,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hReal),
    ENNReal.toReal_ofReal (integral_nonneg hReal),ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hP
  exact hP

set_option linter.unusedVariables false in
set_option maxHeartbeats 2400000 in
/-- One actual jointly Borel signed integrand, with the two charged
squares and the integrated endpoint, ready for each original outer
measure. The normal upper measure still sees exact covariance. -/
theorem actual :
    ∃ K Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Ioo (0:ℝ) 1)
    (hd : 0<dimension (Fin d)) (hdL : Real.log (dimension (Fin d))≤(C.L:ℝ)),
    let u := allowed θ
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ν := heatLaw (prior C) 1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ u
    let Γ := fun s p=>observed Λ ζθ s p H E
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) hist))
    let J := Kex Λ ν
    let ε := (2:ℝ)^(-4*(C.L:ℝ))
    let B := (ENNReal.ofReal (C.q⁻¹^660)*(1+I+J)).toReal
    let Cw := (10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ)
    let rateTape := fun q : T=>∫y,signedRate ζ q.1 q.2 θ E (k q.2) (prior C) r (lift c).adjoint y ∂Γ q.1 q.2
    ∃ (S₀ : T→ℝ) (F D M W : T→ℝ≥0∞),
      Measurable S₀ ∧ Measurable F ∧ Measurable D ∧ Measurable M ∧ Measurable W ∧
      (∀ q : T,q.1∈Icc (0:ℝ) (1/16) → 10≤q.2 → S₀ q=rateTape q) ∧
      (∀ q : T,q.1∈Icc (0:ℝ) (1/16) →
        let p := max 10 q.2
        F q=(∫⁻y,energy C E c ζ u k q.1 p y ∂Γ q.1 p) ∧
        D q=(∫⁻y,charge C H E c ζθ k q.1 p y ∂Γ q.1 p) ∧
        M q=(∫⁻y,covariance C H E c ζθ k q.1 p y ∂Γ q.1 p) ∧
        W q=(∫⁻y,window C H E ζ₀ u k 1 q.1 p y ∂Γ q.1 p)) ∧
      let G := fun q=>4*(I+D q)+2*M q+W q+ENNReal.ofReal ε
      ∀ s∈Icc (0:ℝ) (1/16),
        (∀ p∈Icc 10 (endPoint C.L+2),F (s,p)≠⊤ ∧ G (s,p)≠⊤) ∧
        WindowData C.L Cw S₀ (fun q=>(F q).toReal) (fun q=>(G q).toReal)
          (fun _=>B) (fun _=>B) s := by
  obtain ⟨K,hWin⟩ := V0808GainStarNativeWindow.universal
  obtain ⟨AP,hPos⟩ := V0808GainStarUpperPositionTail.actual
  obtain ⟨AM,hMark⟩ := V0808GainStarPairedMarkPrice.actual
  refine ⟨K,max AP AM,?_⟩
  intro d C hA h H E c hStar hist step ζ θ hd hdL u ξ Λ ν ℓ P k ζ₀ ζθ Γ I J ε B Cw rateTape
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw (prior C) 1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hKL := V0808GainOldEntropy.actual C.frame h hξ hist step (prior C)
  have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
  have hε : ε≤1 := by
    change (2:ℝ)^(-4*(C.L:ℝ))≤1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hL])
  have nε : 0≤ε := by unfold ε; positivity
  have hJtop : J≠⊤ := ENNReal.ofReal_ne_top
  have hItop : I≠⊤ := ENNReal.ofReal_ne_top
  have hBtop : ENNReal.ofReal (C.q⁻¹^660)*(1+I+J)≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,hItop⟩,hJtop⟩)
  obtain ⟨F,D,M,W,mF,mD,mM,mW,hBills⟩ := V0808GainStarPhysicalBills.borel C H E c hStar
    hξ hist step ζ u
  obtain ⟨hE,_,hInv,hX,_,hShift⟩ := geom C H E c hStar
  let S₀ : T→ℝ := fun q=>(domain.indicator
    (fun z : ℝ×T=>∫y,signedRate ζ z.2.1 z.2.2 z.1 E (k z.2.2) (prior C) r (lift c).adjoint y
      ∂observed Λ (scaledReduction ζ (allowed z.1)) z.2.1 z.2.2 rfl E)) (θ,q)
  have mS₀ : Measurable S₀ :=
    (V0808StarCompactGainRateBorel.actual C H hξ hist step ζ E c hStar hX).comp
      (measurable_const.prodMk measurable_id)
  have eqS₀ (q : T) (hs : q.1∈Icc (0:ℝ) (1/16)) (hp : 10≤q.2) : S₀ q=rateTape q := by
    unfold S₀
    rw [Set.indicator_of_mem (show ((θ:ℝ),q)∈domain from ⟨θ.2,hs,hp⟩)]
    have hObs : observed Λ (scaledReduction ζ (allowed θ)) q.1 q.2 rfl E=Γ q.1 q.2 := by
      exact (V0808GainStarHeightCast.observed_eq H Λ (scaledReduction ζ (allowed θ)) q.1 q.2 E).symm
    rw [hObs]
  refine ⟨S₀,F,D,M,W,mS₀,mF,mD,mM,mW,eqS₀,hBills,?_⟩
  intro G s hs
  let U := fun p=>4*(I+D (s,p))+2*M (s,p)+W (s,p)
  have mG : Measurable G :=
    (((measurable_const.mul (measurable_const.add mD)).add
      (measurable_const.mul mM)).add mW).add measurable_const
  have hζθ : uniform ζ₀ u=ζθ := by
    exact V0808GainStarHeightCast.uniform_eq H ζ u
  have covTail := V0808GainStarSharpUpper.actual C H E c hStar hξ hist step ζ₀ u hs
  rw [hζθ] at covTail
  obtain ⟨_f₁,_ν,_,_,_,_,_,_,hP⟩ := covTail
  have hMtail (p : ℝ) (hp : 10≤p) : M (s,p)≤ENNReal.ofReal C.a*(ENNReal.ofReal (3*p)*J) := by
    have h := (hP p hp).2.2.2.2.2
    have hc := (hBills (s,p) hs).2.2.1
    dsimp only at hc
    rw [max_eq_right hp] at hc
    rw [hc]
    exact h
  have hfCap := (hMark C ((le_max_right AP AM).trans hA) H E c hStar hξ hist step I ζ u).2.2 s hs
  have hdCap := hPos C ((le_max_left AP AM).trans hA) H E c hStar hξ hist step ζθ I s hs
  have hWfin (p : ℝ) (hp : 10≤p) : W (s,p)≠⊤ := by
    have hc := (hBills (s,p) hs).2.2.2
    dsimp only at hc
    rw [max_eq_right hp] at hc
    rw [hc]
    have hFin := V0808GainStarB2Finite.actual C H E c hStar Λ ν hKL ζ₀ u k hs hp
      ((V0808CanonicalOldLikelihood.actual C.frame h hξ hist step).2 p hp)
    rw [hζθ] at hFin
    exact hFin
  have hFcap (p : ℝ) (hp : p∈Icc 10 (endPoint C.L+2)) :
      F (s,p)≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+J)) := by
    have hc := (hBills (s,p) hs).1
    dsimp only at hc
    rw [max_eq_right hp.1] at hc
    rw [hc]
    exact hfCap p ⟨hp.1,by linarith only [hp.2]⟩
  have hDcap (p : ℝ) (hp : p∈Icc 10 (endPoint C.L+2)) :
      D (s,p)≤ENNReal.ofReal (C.q⁻¹^577)*(1+J) := by
    have hc := (hBills (s,p) hs).2.1
    dsimp only at hc
    rw [max_eq_right hp.1] at hc
    rw [hc]
    exact hdCap p hp
  have hFinite (p : ℝ) (hp : p∈Icc 10 (endPoint C.L+2)) :
      F (s,p)≠⊤ ∧ U p≠⊤ ∧ G (s,p)≠⊤ := by
    have hT : ENNReal.ofReal (C.q⁻¹^577)*(1+J)≠⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,hJtop⟩)
    have hM := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJtop)) (hMtail p hp.1)
    have hU : U p≠⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (by norm_num)
          (ENNReal.add_ne_top.mpr ⟨hItop,ne_top_of_le_ne_top hT (hDcap p hp)⟩),
         ENNReal.mul_ne_top (by norm_num) hM⟩,hWfin p hp.1⟩
    exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hT) (hFcap p hp),
      hU,ENNReal.add_ne_top.mpr ⟨hU,ENNReal.ofReal_ne_top⟩⟩
  refine ⟨fun p hp=>⟨(hFinite p hp).1,(hFinite p hp).2.2⟩,?_⟩
  refine ⟨?_,?_⟩
  · intro n hn v hv
    have hv₀ : v∈Icc (10:ℝ) (endPoint C.L+2) := by
      have hn₀ : (n:ℝ)+1≤100*(C.L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
      unfold endPoint
      exact ⟨by linarith only [hv.1,show (0:ℝ)≤n by positivity],
        by linarith only [hv.2,hn₀]⟩
    have hvL : v≤100*(C.L:ℝ)+13 := by
      have h := hv₀.2
      unfold endPoint at h
      linarith only [h]
    obtain ⟨hF,hD,hM,hW⟩ := hBills (s,v) hs
    dsimp only at hF hD hM hW
    rw [max_eq_right hv₀.1] at hF hD hM hW
    have hU := (hFinite v hv₀).2.1
    have hU' := hU
    unfold U at hU'
    rw [hD,hM,hW] at hU'
    obtain ⟨hi,hPrice⟩ := hWin C H E c hStar hist step ζ u hs
      (le_add_of_nonneg_right (Nat.cast_nonneg n) : (10:ℝ)≤10+(n:ℝ)) hv hL hd hdL hvL (lt_top_iff_ne_top.mpr hU')
    have hu : (u:ℝ)=(θ:ℝ) := by
      unfold u
      exact allowed_eq ⟨θ.2.1.le,θ.2.2.le⟩
    have hEq : ∀ᵐp ∂((volume : Measure ℝ).restrict (Icc (10+(n:ℝ)) (10+(n:ℝ)+1))),
        S₀ (s,p)=∫y,signedRate ζ s p u E (k p) (prior C) r (lift c).adjoint y ∂Γ s p := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
      rw [eqS₀ (s,p) hs (by linarith only [hp.1,show (0:ℝ)≤n by positivity]),hu]
    refine ⟨hi.congr (hEq.mono (fun _ hp => hp.symm)),?_⟩
    rw [integral_congr_ae (hEq.mono (fun _ hp=>congrArg abs hp))]
    have hGG : (G (s,v)).toReal=(U v).toReal+ε := by
      change (U v+ENNReal.ofReal ε).toReal=_
      rw [ENNReal.toReal_add hU ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal nε]
    change _ ≤ Cw * √((F (s,v)).toReal) * √((G (s,v)).toReal)
    rw [hGG]
    unfold U
    rw [hF,hD,hM,hW]
    exact hPrice
  · let V := terminal C
    have hp : ∀ᵐ p ∂V,p∈Icc (10:ℝ) (endPoint C.L+2) :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun p hp=>⟨by
        have h := hp.1
        unfold endPoint at h
        linarith only [h,hL],hp.2⟩)
    have hF : ∀ᵐ p ∂V,F (s,p)≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+J)) := hp.mono hFcap
    have hD : ∀ᵐ p ∂V,D (s,p)≤ENNReal.ofReal (C.q⁻¹^577)*(1+J) := hp.mono hDcap
    have hG : ∀ᵐ p ∂V,G (s,p)≤4*(I+D (s,p))+
        (2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*p)*J)+W (s,p)+1 := by
      filter_upwards [hp] with p hp
      have hm := mul_le_mul' (show (2:ℝ≥0∞)≤2 from le_rfl) (hMtail p hp.1)
      rw [←mul_assoc] at hm
      exact add_le_add (add_le_add (add_le_add le_rfl hm) le_rfl) (ENNReal.ofReal_le_one.mpr hε)
    have hWB := V0808GainStarNativeB2Tail.actual C H E c hStar hξ hist step ζ u hs
    have hWE (p : ℝ) : W (s,p)=∫⁻y,V0808GainStarNativeB2Tail.payoff C H E ζ u k s (max 10 p) y
        ∂Γ s (max 10 p) := by
      have hBill : W (s,p) = ∫⁻y,window C H E ζ₀ u k 1 s (max 10 p) y ∂Γ s (max 10 p) :=
        (hBills (s,p) hs).2.2.2
      rw [hBill]
      apply lintegral_congr
      intro y
      have hh : (H ▸ ζ₀ : Reduction C.p (h+1))=ζ := V0808GainStarHeightCast.round H ζ
      have hw := V0808GainNativeWindowB2Charge.window_eq C H E hE.smooth
        hInv hShift ζ₀ u k 1 s (max 10 p) y
      dsimp only at hw
      rw [hζθ,hh] at hw
      exact hw
    have hW : (∫⁻p,W (s,p) ∂V)≤2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*J) := by
      simp_rw [hWE]
      exact hWB
    obtain ⟨hFT,hGT⟩ := V0808GainStarChargeScalars.terminal_pair_slack C
      (fun p=>F (s,p)) (fun p=>G (s,p)) (fun p=>D (s,p)) (fun p=>W (s,p)) I J hF hD hG hW
    obtain ⟨iF,hf⟩ := real_integral V (fun p=>F (s,p))
      (mF.comp (measurable_const.prodMk measurable_id)) (hp.mono (fun p hp=>(hFinite p hp).1)) hBtop hFT
    obtain ⟨iG,hg⟩ := real_integral V (fun p=>G (s,p))
      (mG.comp (measurable_const.prodMk measurable_id)) (hp.mono (fun p hp=>(hFinite p hp).2.2)) hBtop hGT
    exact ⟨iF,iG,hf,hg⟩

end
end ColdStartV13.V0808GainStarWindowData
#assert_standard_axioms ColdStartV13.V0808GainStarWindowData.actual
