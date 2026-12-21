import ColdStartV13.V0808TimeOriginalWindowMeasure
import ColdStartV13.V0808TimeOriginalRateSplit
import ColdStartV13.V0808TimeSampledLiteralRate
import ColdStartV13.V0808MixedT4SignedWindowPaid
import ColdStartV13.V0808DirectT4OuterInputs
import ColdStartV13.V0808TimeOuterLiteralSplit

/-! The measured physical mixed rate is the original derivative less
its complete direct (leading plus remainder) part. On every low unit
window it is the exact native signed tape, not a surrogate function.
The sampled high receipts are only used as upper bounds. -/
namespace ColdStartV13.V0808TimeOriginalMixedWindow
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectFromZeroScalar (remainder)
open ColdStartV13.V0808DirectNativeLeadingExact (signed)
open ColdStartV13.V0808DirectT4OuterSample (sampledMeasure)
open ColdStartV13.V0808DirectT4OuterHighSample (envelopeENN envelope)
open ColdStartV13.V0808DirectT4OuterCoefficient (hsBudget specBudget)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4RawScalarTape (lowerWindow)
open ColdStartV13.V0808DirectT4ClockFaceBills (Ew Ew_nonneg Ew_integrable)
open ColdStartV13.V0808DirectT4ClockWindowH (eu)
open ColdStartV13.V0808DirectScalarAbsorption (budget polynomial)
open ColdStartV13.V0808DirectLeadingWindow (written)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "Q" => (ℝ×ℝ)×ℝ

abbrev old (D : Inputs d) := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
abbrev fisherRead (D : Inputs d) := fisher D.C D.depth D.ξ D.hist D.step

def leading (D : Inputs d) : Q→ℝ :=
  letI : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ := zeroLocal D.C.p D.C.H
  native D.C (old D) ζ (signed D.C (old D) ζ)

def direct (D : Inputs d) : Q→ℝ :=
  letI : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ := zeroLocal D.C.p D.C.H
  native D.C (old D) ζ (remainder D.C (old D) ζ)

def actualError (D : Inputs d) (q : Q) : ℝ :=
  V0808TimeSampledLiteralRate.rate D D.count (q.1.1,(q.1.2,q.2)) - leading D q

def mixed (D : Inputs d) (q : Q) : ℝ :=
  actualError D q-direct D q

private theorem rate_reparam (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g : ℝ) :
    let D₀ := canonical C depth hist step time 0 0
    let D := canonical C depth hist step time g 0
    V0808TimeSampledLiteralRate.rate D₀ D₀.count=
      V0808TimeSampledLiteralRate.rate D D.count := by
  intro D₀ D
  have hCount : D₀.count=D.count := by
    simp only [Inputs.count,VisitActualMixedGainTape.paddedRows_length,D₀,D,canonical]
  rw [hCount]; rfl

private theorem upper_real (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈I) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v)
    (hFin : letI : IsProbabilityMeasure (old D) :=
      (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
      envelopeENN D.C (old D) (fisherRead D) ((t,VisitOuterArithmetic.sampleLength (1/16) D.g₁ D.g₂),v)≠⊤) :
    let Γ := D.fullLaw E v
    let W := ∫ y,Ew D E ht v (face D.spare y) ∂Γ
    let U := ∫ y,eu D rv t (face D.spare y) ∂Γ
    letI : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    0≤W ∧ W+U≤envelope D.C (old D) (fisherRead D)
      ((t,VisitOuterArithmetic.sampleLength (1/16) D.g₁ D.g₂),v) := by
  intro Γ W U
  let : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  obtain ⟨_,iW⟩ := Ew_integrable D hξ hpaths ht hv E he hE hEi rv
  have hUp := (V0808MixedT4UpperL2.actual D hξ hpaths ht hv E he rv).2
  have iU : Integrable (eu D rv t) (Γ.map (face D.spare)) :=
    (memLp_two_iff_integrable_sq_norm hUp.aestronglyMeasurable).1 hUp
  have m := (face_meas (d:=d) D.spare).aemeasurable (μ:=Γ)
  have iW' := (integrable_map_measure iW.aestronglyMeasurable m).1 iW
  have iU' := (integrable_map_measure iU.aestronglyMeasurable m).1 iU
  have hW (y) : 0≤Ew D E ht v (face D.spare y) := Ew_nonneg D E ht v _
  have hU (y) : 0≤eu D rv t (face D.spare y) := sq_nonneg _
  refine ⟨integral_nonneg hW,?_⟩
  have h := V0808DirectT4OuterHighAverage.native_bounded D hξ hpaths ht hv E he rv
  have hR := ENNReal.toReal_mono hFin h
  change Integrable (fun y=>Ew D E ht v (face D.spare y)) Γ at iW'
  change Integrable (fun y=>eu D rv t (face D.spare y)) Γ at iU'
  have iSum : Integrable (fun y=>Ew D E ht v (face D.spare y)+eu D rv t (face D.spare y)) Γ := iW'.add iU'
  rw [←ofReal_integral_eq_lintegral_ofReal iSum
    (ae_of_all Γ (fun y=>add_nonneg (hW y) (hU y))),integral_add iW' iU',
    ENNReal.toReal_ofReal (add_nonneg (integral_nonneg hW) (integral_nonneg hU))] at hR
  exact hR

set_option maxHeartbeats 3300000 in
theorem actual :
    ∃ Amin B : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (u : C.ClockChoice)
      (depth : ℕ) (hist : ℕ→ℝ×ℝ) (step time : ℕ),
    let D := canonical C depth hist step time 0 0
    let Λ := old D
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
    let Ipos := fisherRead D
    let F := V0808DirectT4OuterDeltaSample.cost C Λ
    let H := envelope C Λ Ipos
    Measurable (mixed D) ∧ Integrable (direct D) (window C step) ∧
    (∫ q,|direct D q| ∂window C step)≤max (2*(polynomial C).toReal) 32*Real.sqrt C.a*
      ((budget C step Λ (heatLaw (prior C) 1) Ipos).toReal+
        (written C step u Λ (zeroLocal C.p C.H)).toReal) ∧
    (∀ᵐ z ∂sampledMeasure d step,∀j : ℕ,j<100*C.L→∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      Integrable (fun p=>mixed D (z,p)) (lowerWindow (10+(j:ℝ))) ∧
      (∫ p,|mixed D (z,p)| ∂lowerWindow (10+(j:ℝ)))≤(20/9:ℝ)*Real.sqrt (F (z,v))*
        (Real.sqrt (100*(hsBudget v 0 (H (z,v))+specBudget (B:ℝ) C.L v (H (z,v))))+
          Real.sqrt (specBudget (B:ℝ) C.L v (H (z,v))))) := by
  obtain ⟨Az,hAz⟩ := V0808TimeOriginalWindowMeasure.zero
  obtain ⟨Ab,hAb⟩ := V0808TimeTerminalBody.original
  obtain ⟨B,hB⟩ := V0808MixedT4SignedWindowPaid.actual
  refine ⟨max Az Ab,B,?_⟩
  intro d C hA i a u depth hist step time D₀ Λ Ipos F H
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D₀.ξ hist (step+1)).1
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw _ _
  let ζ := zeroLocal C.p C.H
  have hξ : 0<D₀.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hpaths : Function.Injective D₀.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  have hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ :=
    V0808GainOldEntropy.actual C.frame depth hξ hist step (prior C)
  have hI : Ipos≠⊤ := ENNReal.ofReal_ne_top
  have hZero := hAz C ((le_max_left Az Ab).trans hA) i a step Λ
  obtain ⟨mR,⟨M,hM,iR⟩,iD,cD⟩ :=
    V0808DirectFromZeroScalar.actual C step u Λ ν hKL Ipos hI ζ hZero
  have mD : Measurable (direct D₀) :=
    (V0808DirectNativeProject.actual C step Λ ζ M hM (remainder C Λ ζ) mR iR).1
  let leadingENN := V0808DirectLeadingReadFields.cost C Λ ζ
  have hF := (V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ).2
  have hL := V0808DirectLeadingRawId.actual C step u Λ ν hKL ζ M hM
  have mL := V0808DirectLeadingReadFields.cost_meas C Λ ζ
  obtain ⟨iL,_⟩ := V0808DirectPositiveRealMass.actual M leadingENN mL
    (V0808DirectLeadingReadFields.cost_finite C Λ ζ) hL hF
  have mLead : Measurable (leading D₀) := by
    have hLead := (V0808DirectNativeProject.actual C step Λ ζ M hM
      (fun q=> (leadingENN q).toReal) (ENNReal.measurable_toReal.comp mL) iL).1
    rw [show (fun q=>(leadingENN q).toReal)=signed C Λ ζ from
      funext (V0808DirectNativeLeadingExact.fidelity C u Λ ζ)] at hLead
    exact hLead
  have mRotate : Measurable (fun q : Q=>(q.1.1,(q.1.2,q.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have mR₀ := (V0808TimeSampledLiteralRate.measurable_rate D₀ hξ hpaths).comp mRotate
  refine ⟨(mR₀.sub mLead).sub mD,iD,cD,?_⟩
  have hPure := (V0808DirectOriginalClockConditional.actual C depth hξ hist step u ν hKL Ipos hI hZero).2.2
  let ρ := bracketMeasure (C.L:ℝ)
  let μ := sampledMeasure d step
  have hLR : 1≤(C.L:ℝ) := by exact_mod_cast C.pars.2.2
  let : IsProbabilityMeasure ρ := V0808OldBracketL1.bracket_probability hLR
  have hPure' := Measure.ae_ae_of_ae_prod (μ:=μ) (ν:=ρ) hPure
  have hTime : ∀ᵐ z ∂μ,z.1∈Ioo (0:ℝ) (1/2) :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict I) (ν:=law d step)).ae
      V0808TimeOriginalWindowMeasure.interior_time
  have hBody := hAb C ((le_max_right Az Ab).trans hA) i a u depth hξ hist step
  filter_upwards [hPure',hTime,V0808TimeTerminalSampled.supported d step,hBody] with z hP ht hSupport hBody
  intro j hj v hv
  let b := 10+(j:ℝ)
  have hb : 10≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hEnd : b+1≤endPoint C.L := by
    unfold b endPoint
    have hj' : (j:ℝ)+1≤100*(C.L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    linarith only [hj']
  have hv₀ : 10≤v := by linarith only [hb,hv.1]
  have hv₁ := (V0808DirectT4OuterCoefficient.legal_high_window C.L j hj hv).2
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hSupport.2
  let D := canonical C depth hist step time g 0
  obtain ⟨e,he⟩ := V0808ClosedNativeChart.smooth (n:=D.count) C
  let E := e z.1
  obtain ⟨hE,hEC,hEI⟩ := he z.1 hSupport.1
  have hChart : D.Chart z.1 E := hE
  obtain ⟨rv,_⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths hSupport.1 hv₀ E hChart hEC hEI
  obtain ⟨iM,hMpay⟩ := hB C depth hist step time g 0 hSupport.1 hb
    ((show b≤b+1 by linarith).trans hEnd) hv E hChart rv
  have hPureLow := V0808TimeOriginalWindowMeasure.of_bracket hLR hb hEnd hP
  have hLO := (V0808MixedT4SignedTapeL1.actual D hξ hpaths hSupport.1 hb hv hChart hEC hEI rv
    (fun _=>0) measurable_const (fun _=>⟨le_rfl,zero_le_one⟩)).1
  have hEQ : (fun p=>mixed D₀ (z,p))=ᵐ[lowerWindow b]
      V0808MixedT4SignedWindowAbsolute.rate D E z.1 := by
    filter_upwards [hPureLow,hLO] with p hp hpI
    obtain ⟨_,hp₀,hActual⟩ := hp
    obtain ⟨rp,_⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths hSupport.1 hp₀ E hChart hEC hEI
    obtain ⟨hA,hAeq⟩ := hActual D.H D.nw D.time g 0 hg D.paths hpaths E hE
    change (∫ y,V0808DirectOriginalClockConditional.pureClock D.C z.1 p D.H D.nw D.g₁ D.g₂
      (V0808OldBracketL1.likelihood D.C D.depth D.ξ D.hist D.step p) (e z.1) y
      ∂D.fullLaw (e z.1) p)=_ at hAeq
    have hRate := V0808TimeOriginalRateSplit.actual D hξ hpaths hSupport.1 hp₀ e hChart rp hA hpI.1
    have hR := V0808TimeSampledLiteralRate.on_original D hξ hpaths ht hp₀ hSupport.2 hg e he
    unfold mixed actualError
    rw [rate_reparam C depth hist step time g,hR,hRate,hAeq]
    change direct D₀ (z,p)+leading D₀ (z,p)+V0808MixedT4SignedWindowAbsolute.rate D E z.1 p
      -leading D₀ (z,p)-direct D₀ (z,p)=V0808MixedT4SignedWindowAbsolute.rate D E z.1 p
    ring
  have hFreal := V0808DirectT4OuterDeltaSample.actual_read D hξ hpaths hSupport.1 hv₀ E hChart rv
  change V0808DirectT4OuterDeltaSample.cost C Λ ((z.1,VisitOuterArithmetic.sampleLength (1/16) g 0),v)=_ at hFreal
  rw [hg,Prod.eta] at hFreal
  have hFin : envelopeENN C Λ Ipos ((z.1,VisitOuterArithmetic.sampleLength (1/16) g 0),v)≠⊤ := by
    rw [hg]
    let : IsProbabilityMeasure (phaseLaw C.frame depth D₀.ξ hist (step+1)) :=
      (phaseLaw_hasMoment C.frame depth D₀.ξ hist (step+1)).1
    change envelopeENN C (phaseLaw C.frame depth D₀.ξ hist (step+1))
      (fisher C depth D₀.ξ hist step) ((z.1,z.2),v)≠⊤
    rw [V0808DirectT4OuterInputs.envelope_eq C depth hξ hist step hSupport.1 hSupport.2 hv₀]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBody v hv₀ (by linarith only [hv₁]))
  obtain ⟨hW,hWU⟩ := upper_real D hξ hpaths hSupport.1 hv₀ E hChart rv hFin
  change _+_≤envelope C Λ Ipos ((z.1,VisitOuterArithmetic.sampleLength (1/16) g 0),v) at hWU
  rw [hg,Prod.eta] at hWU
  refine ⟨iM.congr hEQ.symm,?_⟩
  rw [integral_congr_ae (hEQ.mono (fun p hp=>congrArg abs hp))]
  rw [←hFreal] at hMpay
  refine hMpay.trans ?_
  exact V0808TimeOuterLiteralSplit.fixed
    (VisitSpectralTailDecay.threshold ((B:ℝ)+8) C.L v) (8*(2:ℝ)^(-4*(C.L:ℝ)))
    v (F (z,v)) _ _ (H (z,v)) hv₀ hW hWU

end
end ColdStartV13.V0808TimeOriginalMixedWindow
#assert_standard_axioms ColdStartV13.V0808TimeOriginalMixedWindow.actual
