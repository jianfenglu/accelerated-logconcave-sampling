import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806FullTreeEstimate
import ColdStartV13.V0808GainAvTail
import ColdStartV13.V0808GainStarChartBinding
import ColdStartV13.V0808GainStarPreshearPayoff
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitTerminalRoughLagPolynomial

/-! Original all-tree-star branch: the exact physical pre-shear
Hilbert payoff on the original sampled length and precision bracket. -/
namespace ColdStartV13.V0808GainStarAv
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
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

/-- Lower Lebesgue integration permits using the exact payoff as
written, without hypothesizing a new joint choice of densities.
Each measurable minorant inherits the *same* two price bounds. -/
theorem av_of_bounds (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos P : ℝ≥0∞) (F : ℝ→ℝ≥0∞)
    (hΩ : (∫⁻s,F s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*budget C step Λ ν Ipos)
    (hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      F s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Kex Λ ν)) :
    (∫⁻s,F s ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  rw [←iSup_lintegral_measurable_le_eq_lintegral F]
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hle=>?_
  exact V0808GainAvTail.actual C step Λ ν Ipos P (ENNReal.ofReal C.a) le_rfl f hf
    ((lintegral_mono hle).trans hΩ) (hTail.mono (fun s hs=>(hle s).trans hs))

theorem observed_le_stock (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (E : S C ≃ S C)
    (hE : Continuous E) (s p : ℝ) (L W : S C→ℝ≥0∞) (hL : Measurable L) :
    (∫⁻ y,L y ∂observed Λ ζ s p H E)≤measureCost C H (1/2) (oneClock C) Λ ζ E s p L W := by
  rw [observed,lintegral_map hL (hE.measurable.comp (measurable_take H))]
  apply lintegral_mono
  intro y
  exact le_self_add.trans le_self_add

def tableFactor (C : Data d) : ℝ≥0∞ :=
  (ENNReal.ofReal (C.q⁻¹^8)+1)*charge C.q+
    ENNReal.ofReal (C.q⁻¹^100)*pricePolynomial C.q⁻¹

/-- Exact original relative score. Its U and raw u are fixed on the
same E, and the array score is corrected before inverting the
canonical physical radius. -/
def payoff (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (ζ : Reduction C.p C.H)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) (y : S C) : ℝ≥0∞ :=
  let μ := gibbs (scaledPotential C.U C.a)
  let J₀ := smoothedPotential μ 1
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let v := 1-∑ i,(c i)^2
  let L := fun z=>Real.log (obs E (raw (k p) b) z/ref μ v (lift c).adjoint z)
  let u := VisitTerminalRoughSelectedFisher.score (k p) J₀
    (VisitActualNativeMomentumEnergy.rawRead b (E.symm y))
  let r := physicalRadius C.q (p:=C.p) (h:=h)
  let R := scale (d:=d) r (fun i=>(bounds C.frame i).1.ne')
  ENNReal.ofReal (‖pos L y-u‖^2+‖R.symm (G L y-lift b (Z (k p) b E y))‖^2)

/-- The full tree requires no chronological Book hypothesis, no new
joint-law premise and no V09 numerical estimate. -/
theorem both : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ],
      let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    (∫⁻ s,∫⁻ p,∫⁻ y,payoff C H E c ζ k s (max 10 p) y
        ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L ∂survivalMeasure d step) ≤
      tableFactor C*ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    (∫⁻ s,∫⁻ p,∫⁻ y,payoff C H E c ζ k s (max 10 p) y
        ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L ∂law d step) ≤
      (ENNReal.ofReal (cutoffConstant C.L)*tableFactor C+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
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
  let A := fun s=>∫⁻ p,T s (max 10 p) ∂bracketMeasure C.L
  have hvol : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hs=>⟨hs.1.le,hs.2.le⟩)
  have hsurv : ∀ᵐ s ∂survivalMeasure d step,s∈Icc (0:ℝ) (1/16) :=
    (withDensity_absolutelyContinuous _ _).ae_le hvol
  have hΩA : (∫⁻ s,A s ∂survivalMeasure d step)≤
      tableFactor C*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
    refine le_trans ?_ hΩ
    apply lintegral_mono_ae
    filter_upwards [hsurv] with s hs
    exact lintegral_mono (fun p=>hle s hs (max 10 p) (le_max_left ..))
  refine ⟨hΩA,av_of_bounds C step Λ ν Ipos (tableFactor C) A hΩA ?_⟩
  · filter_upwards [hvol] with s hs
    have hcap (p : ℝ) (hp : p∈Ioc (10:ℝ) (endPoint C.L)) :
        T s (max 10 p)≤ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by
      rw [max_eq_right hp.1.le]
      exact (hle s hs p hp.1.le).trans (hTail s hs p ⟨hp.1.le,by linarith [hp.2]⟩)
    let _ : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
      VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
    have hpow : (C.q⁻¹)^577≤(C.q⁻¹)^660 :=
      pow_le_pow_right₀ ((by norm_num : (1:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)) (by norm_num)
    calc
      A s ≤ ∫⁻ _ : ℝ,ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) ∂bracketMeasure C.L :=
        lintegral_mono_ae ((VisitCoefficientOmegaResidual.supportP C).mono hcap)
      _ = ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by rw [lintegral_const,measure_univ,mul_one]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl

/-- Compatibility projection of the paired bound to the original Av result. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ],
      let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    (∫⁻ s,∫⁻ p,∫⁻ y,payoff C H E c ζ k s (max 10 p) y
        ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L ∂law d step) ≤
      (ENNReal.ofReal (cutoffConstant C.L)*tableFactor C+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  obtain ⟨Amin,hBoth⟩ := both
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hStar step Λ hΛ ν hKL k hk Ipos ζ
  exact (hBoth C hA H E c hStar step Λ hKL k hk Ipos ζ).2

end
end ColdStartV13.V0808GainStarAv
#assert_standard_axioms ColdStartV13.V0808GainStarAv.av_of_bounds
#assert_standard_axioms ColdStartV13.V0808GainStarAv.observed_le_stock
#assert_standard_axioms ColdStartV13.V0808GainStarAv.actual
#print axioms ColdStartV13.V0808GainStarAv.actual

#assert_standard_axioms ColdStartV13.V0808GainStarAv.both
#print axioms ColdStartV13.V0808GainStarAv.both
