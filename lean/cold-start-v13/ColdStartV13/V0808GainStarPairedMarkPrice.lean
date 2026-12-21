import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarFirstHighMark
import ColdStartV13.V0808GainStarPaidDisplacement
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808GainStarNativeB2
import ColdStartV13.V0808GainEndpointPricedNative

/-! One price for both literal whole-tree upper perturbation marks.
Use the same stock measureCost once, counting its displacement and
lag together before integrating; keep the original precision tail
compensation and both original length measures. -/
namespace ColdStartV13.V0808GainStarPairedMarkPrice
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitAmbientGainPDE (raw raw_jets)
open VisitChartContinuity (obs)
open VisitNativeArrayBilinear (G)
open VisitActualAngularMixed (Z correction)
open VisitNativeTranslatedReference (ref)
open VisitActualNativeMomentumEnergy (rawRead)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitCoefficientPhysicalPath (tangent)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainNativeTangents (compactPath db)
open V0808GainUniformPhysicalTangent (test test_mass)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff pos)
open V0808GainStarAv (payoff tableFactor av_of_bounds)
open VisitTerminalAllMarkOmega (budget)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open VisitLengthEnds (cutoffConstant)
open VisitLengthDensity (law hi)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open GibbsCurvature
open GaussianConvolution (smoothedPotential)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)

private theorem transport_roundtrip {m n : ℕ} (f : ℕ→Type) (e : m=n) (x : f n) :
    (e ▸ ((e.symm ▸ x) : f m) : f n)=x := by
  cases e
  rfl

def energy (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ)
    (s p : ℝ) (y : S C) : ℝ≥0∞ :=
  let μ := gibbs (scaledPotential C.U C.a)
  let r := 1-∑ i,(c i)^2
  let b := compactPath (h:=h) p (uniformRetained ζ s) θ
  let t := db p (tangent (precisionGain p) (uniformRetained ζ s θ) (uniformDirection ζ s))
  let L := fun z=>Real.log (obs E (raw (k p) b) z/ref μ r (lift c).adjoint z)
  let H := G L y-lift b (Z (k p) b E y)
  let W := correction (k p) b t E y
  let R := scale (d:=d) (physicalRadius C.q (p:=C.p) (h:=h)) (fun i=>(bounds C.frame i).1.ne')
  ENNReal.ofReal (‖(precisionGain p) • ((lift b).adjoint W+(lift t).adjoint H)‖^2+‖R.symm H‖^2)

theorem point (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀ y : S C,(E y).1=y.1)
    (hSp : ∀y,peek (j C) (E y)=peek (j C) y)
    (hShift : ∀y u,E (y+atom (j C) u)=E y+atom (j C) u)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hk : ContDiff ℝ 2 (k p)) (hK : ∀ y,0<k p y) (y : S C) :
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let W := VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost E (test ζ s)
      (column (H ▸ ζθ : Reduction C.p (h+1)) s p) (k p) p y
    energy C E c ζ θ k s p y ≤ 3*(payoff C H E c ζθ k s p y+W) := by
  intro ζθ W
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  let D := (lift (d:=d) c).adjoint
  let r := 1-∑i,(c i)^2
  let b := compactPath (h:=h) p (uniformRetained ζ s) θ
  let t := db p (tangent (precisionGain p) (uniformRetained ζ s θ) (uniformDirection ζ s))
  let L := fun z=>Real.log (obs E (raw (k p) b) z/ref μ r D z)
  let H₁ := G L y-lift b (Z (k p) b E y)
  let W₁ := correction (k p) b t E y
  let R := scale (d:=d) (physicalRadius C.q (p:=C.p) (h:=h)) (fun i=>(bounds C.frame i).1.ne')
  let F := (precisionGain p) • ((lift b).adjoint W₁+(lift t).adjoint H₁)
  let Δ := pos L y-VisitTerminalRoughSelectedFisher.score (k p) (smoothedPotential μ 1) (rawRead b (E.symm y))
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  have hr : 0<r := by
    dsimp only [r]
    rw [hc,V0808GainStarPreshearPayoff.mass]
    norm_num
  have hD (u : X) : D (atom (j C) u).2=0 := by
    change (lift c).adjoint (atom (j C) u).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  have hcol : b=column (H ▸ ζθ : Reduction C.p (h+1)) s p := by
    have hh : (H ▸ ζθ : Reduction C.p (h+1))=scaledReduction ζ θ := by
      exact transport_roundtrip (Reduction C.p) H (scaledReduction ζ θ)
    rw [hh]
    exact (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  have hNorm : ‖F‖^2 ≤ 2*(‖W₁‖^2+‖R.symm H₁‖^2) :=
    V0808GainStarFirstHighMark.actual C ζ E hE hI hX μ hr D hD hSp hShift (k p) hk hK hs hp θ y
  have hW : W=ENNReal.ofReal (‖W₁‖^2) := by
    have hw := V0808GainStarPaidDisplacement.charge_point C ζ E hE hI hX μ hr D hD hSp hShift
      (k p) hk hK hs hp θ y
    have hh : (H ▸ ζθ : Reduction C.p (h+1))=scaledReduction ζ θ :=
      transport_roundtrip (Reduction C.p) H (scaledReduction ζ θ)
    have hWcol : W=VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost E (test ζ s)
        (column (scaledReduction ζ θ) s p) (k p) p y :=
      congrArg (fun η : Reduction C.p (h+1)=>
        VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost E (test ζ s) (column η s p) (k p) p y) hh
    exact hWcol.trans hw
  have hPay : payoff C H E c ζθ k s p y=ENNReal.ofReal (‖Δ‖^2+‖R.symm H₁‖^2) := by
    let F₀ := fun (b' : Fin (M C.p h)→ℝ)=>
      let L' := fun z=>Real.log (obs E (raw (k p) b') z/ref μ r D z)
      let u' := VisitTerminalRoughSelectedFisher.score (k p) (smoothedPotential μ 1) (rawRead b' (E.symm y))
      ENNReal.ofReal (‖pos L' y-u'‖^2+‖R.symm (G L' y-lift b' (Z (k p) b' E y))‖^2)
    exact congrArg F₀ hcol.symm
  change ENNReal.ofReal (‖F‖^2+‖R.symm H₁‖^2)≤_
  rw [hPay,hW,←ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  have hnum : ‖F‖^2+‖R.symm H₁‖^2 ≤
      3*(‖Δ‖^2+‖R.symm H₁‖^2+‖W₁‖^2) := by
    nlinarith only [hNorm,sq_nonneg ‖Δ‖,sq_nonneg ‖W₁‖]
  exact (ENNReal.ofReal_le_ofReal hnum).trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat])

/-- Pay the pair on actual Ω and Av, and retain the same pointwise
terminal range. The original one-table defect and the exact physical
displacement are combined before either integral is taken. -/
theorem both : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ],
      let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) ∧
        (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1),
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let T := fun s p=>∫⁻y,energy C E c ζ θ k s p y ∂observed Λ ζθ s p H E
    (∫⁻s,∫⁻p,T s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      (3*tableFactor C)*ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    (∫⁻s,∫⁻p,T s (max 10 p) ∂bracketMeasure C.L ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*(3*tableFactor C)+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    ∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc 10 (endPoint C.L+6),
      T s p≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν)) := by
  obtain ⟨Amin,_Bcap,hGeneral⟩ := V0806FullTreeEstimate.assemble
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hStar step Λ hΛ ν hKL k hk Ipos ζ θ ζθ T
  let : IsProbabilityMeasure Λ := hΛ
  obtain ⟨_H₀,Cpost,E₀,hChart,hC,hI,hC₀,hI₀,hReads,_hOld,hPaid⟩ := hGeneral C hA
  have hEq : E=native E₀ := V0808GainStarChartBinding.actual C H E c hStar E₀ 0 0
    (hChart ▸ hReads 0 0)
  subst E
  let E := native E₀
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  obtain ⟨_,_,_,_,hX,_,_⟩ := V0808GainStarNativeB2.material C H E c hStar
  let j₀ : Fin (M C.p h) := Fin.last (physicalCount C.p h+size C.p h)
  have hTransport :
      (∀ y : State d (M C.p h),peek j₀ (E y)=peek j₀ y) ∧
      (∀ (y : State d (M C.p h)) (u : Space d),E (y+atom j₀ u)=E y+atom j₀ u) := by
    obtain ⟨F₀,hF,_,h₁,h₂,_⟩ := hStar
    have hF' : E=native F₀ := hF
    have hh := VisitTerminalFullArrayPack.actual F₀ h₁ h₂
    constructor
    · intro y
      rw [hF']
      exact hh.2.2.2.1 y
    · intro y u
      rw [hF']
      exact hh.2.2.2.2 y u
  obtain ⟨hSp,hShift⟩ := hTransport
  let v : ℝ→ℝ→Fin (M C.p h)→ℝ := fun s _=>test ζ s
  have hv : ∀s∈Icc (0:ℝ) (1/16),∀p : ℝ,10≤p→∑i,(v s p i)^2≤4 := by
    intro s hs p _hp
    exact (test_mass C.p1 ζ s).trans
      ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))
  obtain ⟨_,hΩ,hTail⟩ := hPaid step Λ hKL k hk Ipos ζθ v hv
  let μ := gibbs (scaledPotential C.U C.a)
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let w := Real.sqrt (1-(1/2:ℝ)^2)
  let J₀ := smoothedPotential μ 1
  let J₁ := smoothedPotential μ w
  obtain ⟨hJ₀,_,_,_,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU
    C.hlip C.x₀ C.hmode (by norm_num : 0<(1:ℝ)) (le_refl (1:ℝ))
  let R := scale (d:=d) (physicalRadius C.q (p:=C.p) (h:=h)) (fun i=>(bounds C.frame i).1.ne')
  let b := fun s p=>column (H ▸ ζθ : Reduction C.p (h+1)) s p
  let f := fun s p=>VisitStackAuxiliaryBPNativeRawCovector.rel J₀ (k p) (b s p)
  let g := fun s p=>obs (native (E₀.trans (shearPack (1/2)))) (raw (k p) (b s p))
  let F := fun s p=>(VisitStackAuxiliaryBPAmbientScore.rel (g s p) J₁) ∘
    shearAmbient (p:=C.p) (h:=h) (1/2)
  let L := fun s p=>VisitStackOriginalWeightedPayoffMeasurable.cost R
    (fun y=>fderiv ℝ (F s p) y-fderiv ℝ (f s p) (E.symm y))
  let W := fun s p=>VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost E (v s p) (b s p) (k p) p
  let M₀ := fun s p=>measureCost C H (1/2) (oneClock C) Λ ζθ E s p (L s p) (W s p)
  have hC₁ : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))) := hChart ▸ hC
  have hI₁ : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))).symm := hChart ▸ hI
  have hle (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) :
      T s p≤3*M₀ s p := by
    obtain ⟨hkS,hkP,_hkLaw⟩ := hk p hp
    obtain ⟨hfS,hfP⟩ := raw_jets (k p) hkS hkP (b s p)
    have hLog := V0808GainStarPreshearPayoff.likelihood μ E₀ hC₀ hI₀ hC₁ hI₁
      (raw (k p) (b s p)) hfS hfP c hc
    have hPay : L s p=payoff C H E c ζθ k s p := by
      funext y
      have hh := V0808GainStarPreshearPayoff.square J₀ (hJ₀.differentiable (by norm_num))
        (k p) hkS hkP (b s p) E R (F s p) y
      dsimp only at hh
      let squareRead : (State d (M C.p h)→ℝ)→ℝ≥0∞ := fun U=>
        ENNReal.ofReal
          (‖pos U y-VisitTerminalRoughSelectedFisher.score (k p) J₀
            (rawRead (b s p) (E.symm y))‖^2+
            ‖R.symm (G U y-lift (b s p) (Z (k p) (b s p) E y))‖^2)
      let nativeLog : State d (M C.p h)→ℝ := fun z=>
        Real.log (obs E (raw (k p) (b s p)) z/ref μ (1-∑ i,(c i)^2) (lift c).adjoint z)
      have hBegin : L s p y=squareRead (F s p) := hh
      have hMid : F s p=nativeLog := hLog
      have hEnd : squareRead nativeLog=payoff C H E c ζθ k s p y := rfl
      exact hBegin.trans ((congrArg squareRead hMid).trans hEnd)
    let q := E ∘ VisitStackAuxiliaryFixedLengthObservedLaw.take H
    let P := VisitStackAuxiliaryFixedLengthObservedLaw.wide Λ ζθ s p
    let U := energy C E c ζ θ k s p
    have hm : Measurable q := hC₀.continuous.measurable.comp
      (VisitStackAuxiliaryFixedLengthObservedLaw.measurable_take H)
    change (∫⁻y,U y ∂P.map q)≤3*M₀ s p
    refine (lintegral_map_le U hm.aemeasurable).trans ?_
    change (∫⁻y,U (q y) ∂P)≤3*(∫⁻y,L s p (q y)+W s p (q y)+
      VisitStackAuxiliaryFixedLengthWholeArrayOmega.costs C H (1/2) (oneClock C) Λ ζθ s p y ∂P)
    rw [←lintegral_const_mul' (3:ℝ≥0∞) _ (by norm_num)]
    apply lintegral_mono
    intro y
    refine (point C H E c hStar hC₀ hI₀ hX hSp hShift ζ θ k hs hp hkS hkP (q y)).trans ?_
    rw [←hPay]
    exact mul_le_mul' le_rfl le_self_add
  have hvol : ∀ᵐs ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hs=>⟨hs.1.le,hs.2.le⟩)
  have hsurv : ∀ᵐs ∂survivalMeasure d step,s∈Icc (0:ℝ) (1/16) :=
    (withDensity_absolutelyContinuous _ _).ae_le hvol
  have hΩ' : (∫⁻s,∫⁻p,T s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      (3*tableFactor C)*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
    calc
      _ ≤ ∫⁻s,∫⁻p,3*M₀ s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step := by
        apply lintegral_mono_ae
        filter_upwards [hsurv] with s hs
        exact lintegral_mono (fun p=>hle s hs (max 10 p) (le_max_left ..))
      _ = 3*(∫⁻s,∫⁻p,M₀ s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step) := by
        simp only [lintegral_const_mul' (3:ℝ≥0∞) _ (by norm_num)]
      _ ≤ 3*(tableFactor C*ENNReal.ofReal C.a*budget C step Λ ν Ipos) := mul_le_mul' le_rfl hΩ
      _ = _ := by ac_rfl
  have hRough (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : p∈Icc 10 (endPoint C.L+6)) :
      T s p≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν)) :=
    (hle s hs p hp.1).trans (mul_le_mul' le_rfl (hTail s hs p hp))
  refine ⟨hΩ',av_of_bounds C step Λ ν Ipos (3*tableFactor C) _ hΩ' ?_,hRough⟩
  filter_upwards [hvol] with s hs
  have hCap (p : ℝ) (hp : p∈Ioc (10:ℝ) (endPoint C.L)) :
      T s (max 10 p)≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν)) := by
    rw [max_eq_right hp.1.le]
    exact hRough s hs p ⟨hp.1.le,by linarith [hp.2]⟩
  let _ : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hq := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hq₀ : 0≤C.q⁻¹ := by linarith
  have hq₁ : 1≤C.q⁻¹ := by linarith
  have hnum : (3:ℝ)*(C.q⁻¹)^577≤(C.q⁻¹)^660 := calc
    _ ≤ (C.q⁻¹)^2*(C.q⁻¹)^577 :=
      mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ)≤2^2).trans
        (pow_le_pow_left₀ (by norm_num) hq 2)) (pow_nonneg hq₀ _)
    _ = (C.q⁻¹)^(2+577) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hq₁ (by norm_num)
  calc
    _ ≤ ∫⁻_ : ℝ,3*(ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν)) ∂bracketMeasure C.L :=
      lintegral_mono_ae ((VisitCoefficientOmegaResidual.supportP C).mono hCap)
    _ = ENNReal.ofReal ((3:ℝ)*(C.q⁻¹)^577)*(1+Kex Λ ν) := by
      rw [lintegral_const,measure_univ,mul_one,←mul_assoc,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hnum) le_rfl

/-- The actual canonical old history instantiates the two original
averages and the terminal cap without a source-law or KL premise. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ {ξ : ℝ},0<ξ→∀ (history : ℕ→ℝ×ℝ) (step : ℕ) (Ipos : ℝ≥0∞)
      (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1),
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let μ := gibbs (scaledPotential C.U C.a)
    let ν := heatLaw μ 1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let T := fun s p=>∫⁻y,energy C E c ζ θ k s p y ∂observed Λ ζθ s p H E
    (∫⁻s,∫⁻p,T s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      (3*tableFactor C)*ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    (∫⁻s,∫⁻p,T s (max 10 p) ∂bracketMeasure C.L ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*(3*tableFactor C)+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    ∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc 10 (endPoint C.L+6),
      T s p≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν)) := by
  obtain ⟨Amin,hBoth⟩ := both
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hStar ξ hξ history step Ipos ζ θ Λ μ ν ℓ P k ζθ T
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  exact hBoth C hA H E c hStar step Λ (V0808GainOldEntropy.actual C.frame h hξ history step μ)
    k (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2 Ipos ζ θ

end
end ColdStartV13.V0808GainStarPairedMarkPrice
#assert_standard_axioms ColdStartV13.V0808GainStarPairedMarkPrice.point
#assert_standard_axioms ColdStartV13.V0808GainStarPairedMarkPrice.both
#assert_standard_axioms ColdStartV13.V0808GainStarPairedMarkPrice.actual
#print axioms ColdStartV13.V0808GainStarPairedMarkPrice.actual
