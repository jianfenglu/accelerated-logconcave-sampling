import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarUpperPositionPrice
import ColdStartV13.V0806FullTreeEstimate
import ColdStartV13.V0808GainAvTail
import ColdStartV13.V0808GainStarChartBinding
import ColdStartV13.V0808GainStarPreshearPayoff
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitTerminalRoughLagPolynomial

/-! Exact star upper position energy on the original terminal two-unit
window. The rough mark tariff is exposed here before the central
bracket is applied. No enlargement of the numerical payoff. -/
namespace ColdStartV13.V0808GainStarUpperPositionTail
open Set MeasureTheory ProbabilityTheory InformationTheory
open ClockScheduledHstarPrice (Data)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open ClockScheduledRetainedColumn (Reduction)
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw raw_jets)
open VisitNativeArrayBilinear (G)
open VisitActualAngularMixed (Z)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open VisitTerminalAllMarkOmega (charge budget)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open VisitLengthEnds (cutoffConstant)
open VisitLengthDensity (law hi)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open GibbsCurvature
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open VisitJointPhaseWhite VisitObservedPhaseWhite RelativeDeBruijn
open VisitSparePhysical (precisionGain)
open V0808GainStarPreshearPayoff (pos)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarAv (payoff observed_le_stock)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open V0808CanonicalOldLikelihood (canonical)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

theorem payoff_rough : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (_step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ],
      let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    ∀ (_Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    ∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc (10:ℝ) (endPoint C.L+6),
      (∫⁻ y,payoff C H E c ζ k s p y ∂observed Λ ζ s p H E)≤
        ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by
  obtain ⟨Amin,Bcap,hGeneral⟩ := V0806FullTreeEstimate.assemble
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hStar step Λ hΛ ν hKL k hk Ipos ζ
  obtain ⟨H₀,Cpost,E₀,hChart,hC,hI,hC₀,hI₀,hReads,_hOld,hPaid⟩ := hGeneral C hA
  have hEq : E=native E₀ := V0808GainStarChartBinding.actual C H E c hStar E₀ 0 0
    (hChart ▸ hReads 0 0)
  have hc : c=V0808GainStarPreshearPayoff.starCoeff C.p h := by
    obtain ⟨_,_,hc,_,_,_⟩ := hStar
    exact hc
  subst E
  let v : ℝ→ℝ→Fin (M C.p h)→ℝ := fun _ _ _=>0
  have hv : ∀ s∈Icc (0:ℝ) (1/16),∀p:ℝ,10≤p→∑j,(v s p j)^2≤4 := by
    simp [v]
  obtain ⟨_hExact,hΩ,hTail⟩ := hPaid step Λ hKL k hk Ipos ζ v hv
  let μ := gibbs (scaledPotential C.U C.a)
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let w := Real.sqrt (1-(1/2:ℝ)^2)
  let J₀ := smoothedPotential μ 1
  let J₁ := smoothedPotential μ w
  obtain ⟨hJ₀,_,_,_,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU
    C.hlip C.x₀ C.hmode (by norm_num : 0<(1:ℝ)) (le_refl (1:ℝ))
  obtain ⟨hJ₁,_,_,_,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU
    C.hlip C.x₀ C.hmode (show 0<w from Real.sqrt_pos.mpr (by norm_num)) (show w≤1 from Real.sqrt_le_one.mpr (by norm_num))
  let C₀ := native E₀
  let R := scale (d:=d) (physicalRadius C.q (p:=C.p) (h:=h)) (fun i=>(bounds C.frame i).1.ne')
  let b := fun s p=>column (H ▸ ζ : Reduction C.p (h+1)) s p
  let f := fun s p=>VisitStackAuxiliaryBPNativeRawCovector.rel J₀ (k p) (b s p)
  let g := fun s p=>obs (native (E₀.trans (shearPack (1/2)))) (raw (k p) (b s p))
  let F := fun s p=>(VisitStackAuxiliaryBPAmbientScore.rel (g s p) J₁) ∘
    shearAmbient (p:=C.p) (h:=h) (1/2)
  let L := fun s p=>VisitStackOriginalWeightedPayoffMeasurable.cost R
    (fun y=>fderiv ℝ (F s p) y-fderiv ℝ (f s p) (C₀.symm y))
  let W := fun s p=>VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ (v s p) (b s p) (k p) p
  let M₀ := fun s p=>measureCost C H (1/2) (oneClock C) Λ ζ C₀ s p (L s p) (W s p)
  let T := fun s p=>∫⁻ y,payoff C H C₀ c ζ k s p y ∂observed Λ ζ s p H C₀
  have hC₁ : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))) := hChart ▸ hC
  have hI₁ : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))).symm := hChart ▸ hI
  have hle (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) :
      T s p≤M₀ s p := by
    obtain ⟨hkS,hkP,hkLaw⟩ := hk p hp
    obtain ⟨hfS,hfP⟩ := raw_jets (k p) hkS hkP (b s p)
    have hf₁ := V0808GainStarPreshearPayoff.likelihood μ E₀ hC₀ hI₀ hC₁ hI₁
      (raw (k p) (b s p)) hfS hfP c hc
    have hPay : L s p=payoff C H C₀ c ζ k s p := by
      funext y
      have hh := V0808GainStarPreshearPayoff.square J₀ (hJ₀.differentiable (by norm_num))
        (k p) hkS hkP (b s p) C₀ R (F s p) y
      dsimp only at hh
      let squareRead : (State d (M C.p h)→ℝ)→ℝ≥0∞ := fun U =>
        ENNReal.ofReal
          (‖pos U y-VisitTerminalRoughSelectedFisher.score (k p) J₀
            (VisitActualNativeMomentumEnergy.rawRead (b s p) (C₀.symm y))‖^2+
            ‖R.symm (G U y-lift (b s p) (Z (k p) (b s p) C₀ y))‖^2)
      let nativeLog : State d (M C.p h)→ℝ := fun z=>
        Real.log (obs C₀ (raw (k p) (b s p)) z/ref μ (1-∑ i,(c i)^2) (lift c).adjoint z)
      have hStart : L s p y=squareRead (F s p) := hh
      have hLog : F s p=nativeLog := hf₁
      have hFinish : squareRead nativeLog=payoff C H C₀ c ζ k s p y := rfl
      exact hStart.trans ((congrArg squareRead hLog).trans hFinish)
    have hLM : Measurable (L s p) :=
      VisitStackOriginalWeightedPayoffMeasurable.actual Λ C.p1 ζ H hs hp (k p)
        hkS hkP hkLaw E₀ hI₀.continuous hC₁ hI₁
        J₀ J₁ (hJ₀.of_le (by norm_num)) (hJ₁.of_le (by norm_num)) R
    change (∫⁻ y,payoff C H C₀ c ζ k s p y ∂observed Λ ζ s p H C₀)≤_
    rw [←hPay]
    exact observed_le_stock C H Λ ζ C₀ hC₀.continuous s p (L s p) (W s p) hLM
  intro s hs p hp
  exact (hle s hs p hp.1).trans (hTail s hs p hp)

theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ {ξ : ℝ},0<ξ→∀ (history : ℕ→ℝ×ℝ) (step : ℕ)
      (ζ : Reduction C.p C.H) (_Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
    ∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc (10:ℝ) (endPoint C.L+2),
      (∫⁻y,V0808GainStarUpperPositionPrice.charge C H E c ζ k s p y
        ∂observed Λ ζ s p H E)≤ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by
  obtain ⟨Amin,hBoth⟩ := payoff_rough
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hm ξ hξ history step ζ Ipos Λ ℓ P k ν
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  have he : PricedThird E ∧ Priced E.symm := by
    obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hm
    exact V0808GainEndpointPricedNative.actual C E₀
      (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  have hI : ContDiff ℝ 3 E.symm := by
    obtain ⟨E₀,rfl,_,h₁,h₂,_⟩ := hm
    exact (VisitTerminalFullArrayPack.actual E₀ h₁ h₂).2.1
  have hOld := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  intro s hs p hp
  obtain ⟨_,_,hT⟩ := V0808GainNativeHaarOrigin.finite C.frame h hξ history step
    C.p1 ζ H hs hp.1 E he.1.smooth hI he.1.price he.2
  have hPay := hBoth C hA H E c hm step Λ
    (V0808GainOldEntropy.actual C.frame h hξ history step μ) k hOld.2 Ipos ζ
    s hs p ⟨hp.1, by linarith [hp.2]⟩
  exact (lintegral_mono (V0808GainStarUpperPositionPrice.point C H E c hm ζ k s p hT)).trans hPay

end
end ColdStartV13.V0808GainStarUpperPositionTail
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPositionTail.payoff_rough
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPositionTail.actual
