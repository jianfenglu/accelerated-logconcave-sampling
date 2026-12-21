import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarFullAngular
import ColdStartV13.V0808GainStarEndpointOne
import ColdStartV13.V0808GainStarTimeAnchor
import ColdStartV13.V0808GainStarNormalPoly
import ColdStartV13.V0808OriginalGainTimeAnchor
import ColdStartV13.V0808OriginalGainTimeBudget
import ColdStartV13.V0808OriginalDeltaRead
import ColdStartV13.V0808OldBracketMeasurable
import ColdStartV13.VisitPathLengthFTC
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn

/-! Exact hfull for the original gain/time receiver, including the
literal θ=1 and θ=0 anchors and original signed budget. -/
namespace ColdStartV13.V0808GainStarHfull
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ContDiff
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size paths_inj)
open ClockScheduledRetainedColumn (Reduction)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808PaidGainHessian (prior)
open V0808StarCompactGainDerivative (expected)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808GainNativeTangents (compactPath)
open VisitStackAuxiliaryFixedLengthColumn (column)
open V0808UniformGainColumn (scaledReduction uniformRetained)
open V0808GainStarZeroRootRead (zeroScale)
open V0808GainStarTimeAnchor (zeroPair)
open V0808OldPositionFisher (potential)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths pastKernel_eq_frozenPhase)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open VisitMatrixEntropyEndpoints (dimension)
open V0903TimeUnitEndpoint (unit)
open VisitTerminalNativeTail (Kex)
open V0808GainStarNormalPoly (coefficient)
open V0106PrefixReceiver (Hist n theta T p maxExtended)
open V0106EndToEndReceiver (admissible)
open V0106SharedMeasuredEndpoint (fullPair delta)
open V0808TimeOriginalPrefix (F C₀)
open GibbsCurvature (gibbs)
noncomputable section
variable {d : ℕ}
local notation "r" => (1-(1/2:ℝ)^2)

private theorem dimension_price (C : Data d) (hd : 0<d) :
    Real.log (dimension (Fin d))≤(C.L:ℝ) := by
  have hd₁ : (0:ℝ)<d := by exact_mod_cast hd
  have hc : (d:ℝ)≤(C.k:ℝ)^(C.k^2) := by
    exact (le_max_left _ _).trans ((le_max_left _ _).trans
      (Precision.selected_fit C.A (Precision.size d C.eps)).2)
  have hA : (1:ℝ)≤C.A := by exact_mod_cast (show 1≤C.A from by have := C.hA; omega)
  have hLog2 : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hs : 0≤(C.s:ℝ) := Nat.cast_nonneg _
  have hLogK : Real.log (C.k:ℝ)≤(C.s:ℝ)*C.A := by
    change Real.log (((2:ℕ)^C.s:ℕ):ℝ)≤_
    rw [Nat.cast_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_left (hLog2.trans hA) hs
  unfold dimension
  rw [Fintype.card_fin]
  calc
    _≤Real.log ((C.k:ℝ)^(C.k^2)) := Real.log_le_log hd₁ hc
    _=((C.k^2:ℕ):ℝ)*Real.log (C.k:ℝ) := Real.log_pow _ _
    _≤((C.k^2:ℕ):ℝ)*((C.s:ℝ)*C.A) := mul_le_mul_of_nonneg_left hLogK (Nat.cast_nonneg _)
    _=(C.L:ℝ) := by unfold Data.L Precision.bits;push_cast;ring

set_option maxHeartbeats 2200000 in
theorem actual :
    ∃ K A : ℕ,∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d),
      A≤C.A → admissible C → ∀ (hist : Hist) (step : ℕ),
    let D := V0808MixedT4WeightedQ.canonical C (n C) hist step 0 0 0
    let μ := law d (step+1)
    |delta C hist (step+1)-(∫s,F D (1/2) s-C₀ D ∂μ)|≤
      coefficient K C*T C hist (step+1) := by
  obtain ⟨K,AA,hAng⟩ := V0808GainStarFullAngular.actual
  obtain ⟨A1,hOne⟩ := V0808GainStarEndpointOne.actual
  obtain ⟨AI,hInt⟩ := V0808OriginalDeltaRead.full_integrable
  refine ⟨K,max (max AA A1) AI,?_⟩
  intro d _ C hA hAdm hist step D μ
  have hAA := ((le_max_left AA A1).trans (le_max_left (max AA A1) AI)).trans hA
  have hA1 := ((le_max_right AA A1).trans (le_max_left (max AA A1) AI)).trans hA
  have hAI := (le_max_right (max AA A1) AI).trans hA
  have hd : 0<d := hAdm.2.1
  let u₀ : C.ClockChoice := fun _ _=>⟨0,by norm_num⟩
  obtain ⟨H,E,c,hStar,hE,hI,hX,hSp,_⟩ :=
    V0808GainEndpointStarMaterial.actual C (by norm_num : (1/2:ℝ)∈Icc 0 (1/2)) u₀
  let ζ := unit C.p (n C)
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw (prior C) 1
  let ρ := bracketMeasure C.L
  let : IsProbabilityMeasure ρ := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let K₀ := V0808OldBracketL1.likelihood C (n C) (theta C) hist step
  let e := fun q : ℝ×ℝ=>expected Λ ζ q.1 q.2 E (K₀ q.2) (prior C) r (lift c).adjoint
  let Δ := fun q=>e q 1-e q 0
  let U := fun s=>∫p,Δ (s,p) ∂ρ
  let I := ENNReal.ofReal
    (canonicalFisher C.frame (n C) (theta C) (potential C) (step+1) (pastLengths (step+1) hist))
  let J := Kex Λ ν
  let Q := (C.maximum step Λ).toReal+I.toReal+(theta C)*J.toReal+(Precision.ε₀ C.A C.k)^2
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hKL := V0808GainOldEntropy.actual C.frame (n C) hξ hist step (prior C)
  have hMu : μ=law d step :=
    (V0903QuantitativeScalarLength.actual d (step+1)).trans
      (V0903QuantitativeScalarLength.actual d step).symm
  have hSupport : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16) :=
    (VisitPathLengthFTC.support d (step+1)).mono (fun s hs=>⟨hs.1,hs.2⟩)
  have hDim : 0<dimension (Fin d) := by
    unfold dimension
    rw [Fintype.card_fin]
    exact_mod_cast hd
  obtain ⟨hProd,_,hAbs⟩ := hAng C hAA H E c hStar hist step ζ hDim (dimension_price C hd)
    μ measure_univ.le (Or.inr hMu) hSupport
  have hAbs : (∫s,|U s| ∂μ)≤coefficient K C*Q := hAbs
  have hUI : Integrable U μ := hProd.integral_prod_left
  have hFull : ∀ᵐ s ∂μ,Integrable (fun p=>e (s,p) 1) ρ ∧
      fullPair C hist (step+1) s=∫p,e (s,p) 1 ∂ρ := by
    rw [hMu]
    exact hOne C hA1 hd H E c hStar hist step
  have hPath : Function.Injective D.paths := paths_inj C.p (n C)
  have hZero := V0808GainStarTimeAnchor.actual_av D H hξ hPath u₀ ζ E c hStar hE hI hX hSp
  have hAllow : allowed (0:ℝ)=zeroScale := by
    apply Subtype.ext
    exact allowed_eq (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have hZeroPair (s p : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
      e (s,p) 0=zeroPair D ζ E c s p := by
    unfold e expected zeroPair
    dsimp only
    rw [hAllow]
    have hB := (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp zeroScale).2.1
    change compactPath (h:=n C) p (uniformRetained ζ s) (0:ℝ)=column (scaledReduction ζ zeroScale) s p at hB
    rw [hB]
    rfl
  have hF : ∀ᵐ s ∂μ,∫p,e (s,p) 0 ∂ρ=F D (1/2) s := by
    rw [hMu] at hSupport ⊢
    filter_upwards [hZero,hSupport] with s h hs
    refine (integral_congr_ae ?_).trans h
    filter_upwards [VisitCoefficientOmegaResidual.supportP C] with p hp
    exact hZeroPair s p hs hp.1.le
  have hPairInt : Integrable (fun s=>fullPair C hist (step+1) s) μ := hInt C hAI hAdm hist (step+1)
  have hUeq : U=ᵐ[μ] fun s=>fullPair C hist (step+1) s-F D (1/2) s := by
    filter_upwards [hFull,hF,hProd.prod_right_ae] with s h1 h0 iD
    have iE₀ : Integrable (fun p=>e (s,p) 0) ρ := by
      apply (h1.1.sub iD).congr
      exact ae_of_all _ (fun p=>by change e (s,p) 1-(e (s,p) 1-e (s,p) 0)=e (s,p) 0;ring)
    change (∫p,e (s,p) 1-e (s,p) 0 ∂ρ)=_
    rw [integral_sub h1.1 iE₀,h0,←h1.2]
  have hFI : Integrable (fun s=>F D (1/2) s) μ := by
    apply (hPairInt.sub hUI).congr
    refine hUeq.mono (fun s hs=>?_)
    change fullPair C hist (step+1) s-U s=F D (1/2) s
    change U s=fullPair C hist (step+1) s-F D (1/2) s at hs
    rw [hs,sub_sub_cancel]
  have hT0 : Q=T C hist (step+1) := by
    let TT := V0808GainAvTail.bill C step Λ ν I
    have hMax := V0808GainTableMaximumFinite.fin C step Λ ν hKL
    have hMax₀ : maxExtended C hist (step+1)≠⊤ := by
      change C.maximum (step+1) Λ≠⊤
      rw [←V0903QuantitativeClockIndex.maximum C step (step+1) Λ]
      exact hMax
    have hOld : V0106PrefixReceiver.h C (step+1) (pastLengths (step+1) hist)≠⊤ := by
      unfold V0106PrefixReceiver.h KineticActualHistoryAveraging.sourcePhaseEntropy
      rw [pastKernel_eq_frozenPhase C.frame (n C) (theta C) (step+1) hist,
        ←V0808OriginalGainTimeBudget.target C]
      exact hKL
    have hT := (V0808OriginalGainTimeBudget.actual C hist step hOld hMax₀).2
    have hIfin : I≠⊤ := ENNReal.ofReal_ne_top
    have hXfin : ENNReal.ofReal (theta C)*J≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hMI := ENNReal.add_ne_top.mpr ⟨hMax,hIfin⟩
    have hMX := ENNReal.add_ne_top.mpr ⟨hMI,hXfin⟩
    have hEfin : ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have nE : 0≤Precision.ε₀ C.A C.k := (Precision.ε₀_pos (by have := C.k16; omega)).le
    have hTT : TT.toReal=Q := by
      change (C.maximum step Λ+I+ENNReal.ofReal (theta C)*J+
        ENNReal.ofReal (Precision.ε₀ C.A C.k)^2).toReal=Q
      rw [ENNReal.toReal_add hMX hEfin,ENNReal.toReal_add hMI hXfin,
        ENNReal.toReal_add hMax hIfin,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hξ.le,ENNReal.toReal_ofReal nE]
    exact hTT.symm.trans hT
  have hPayment : |∫s,U s ∂μ|≤coefficient K C*T C hist (step+1) := calc
    _≤∫s,|U s| ∂μ := abs_integral_le_integral_abs
    _≤_ := hT0 ▸ hAbs
  have h0 : C₀ D=p C (step+1) (pastLengths (step+1) hist) :=
    V0808OriginalGainTimeAnchor.actual C hist step 0
  have hPairRead : (∫s,fullPair C hist (step+1) s ∂μ)=
      ∫s,fullPair C hist (step+1) s ∂KineticLengthHistoryLaw.lengthScalarLaw := by
    rw [show μ=KineticLengthHistoryLaw.lengthScalarLaw from V0903QuantitativeScalarLength.actual d (step+1)]
  unfold delta
  rw [←hPairRead,h0,integral_sub hFI (integrable_const _)]
  have hpConst : (∫ _ : ℝ,p C (step+1) (pastLengths (step+1) hist) ∂μ)=
      p C (step+1) (pastLengths (step+1) hist) := by simp
  rw [hpConst,sub_sub_sub_cancel_right,←integral_sub hPairInt hFI,←integral_congr_ae hUeq]
  exact hPayment

end
end ColdStartV13.V0808GainStarHfull
#assert_standard_axioms ColdStartV13.V0808GainStarHfull.actual
