import ColdStartV13.V0808DirectT4OuterHighAverage
import ColdStartV13.V0808TimeTerminalBody

/-! The literal compact outer F/G functions pass the native terminal-strip
and body finiteness requirements. The physical chart is needed for the
pointwise comparisons, not for Borel selection on sampled (t,s). -/
namespace ColdStartV13.V0808DirectT4OuterInputs
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitLengthDensity (lo hi)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808InitialHEBWeightedRay (cost gram)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808DirectT4OuterSample (sampledMeasure)
open ColdStartV13.V0808DirectT4OuterHighSample (envelopeENN envelope lag_fixed weight_fixed)
open ColdStartV13.V0808TimeTerminalSampled (F H supported)
open ColdStartV13.V0808TimeTerminalCompact (cap)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.HeatTail (heatLaw)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "S" => Icc (0:ℝ) (1/16)
local notation "P" => (ℝ×ℝ)×ℝ

private theorem cost_read (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈I) (hp : 10≤p) :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let r := sampleLength (1/16) D.g₁ D.g₂
    pricedRead (grid:=D.C.p) D.C.H Λ r p (cost D.C t)=
      pricedRead (grid:=D.C.p) D.C.H Λ r p (star D.C t)+
        ENNReal.ofReal ((12*priceC D.C.q)^2*D.C.a)*pricedRead (grid:=D.C.p) D.C.H Λ r p (gram D.C) := by
  let C := D.C
  let Λ := phaseLaw C.frame D.depth D.ξ D.hist (D.step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame D.depth D.ξ D.hist (D.step+1)).1
  let r := sampleLength (1/16) D.g₁ D.g₂
  let k := V0808OldBracketL1.likelihood C D.depth D.ξ D.hist D.step p
  obtain ⟨hk,hkP,hK⟩ := (V0808CanonicalOldLikelihood.actual C.frame D.depth hξ D.hist D.step).2 p hp
  let E := Equiv.refl D.Ambient
  exact (V0808InitialHeldWeightedPrices.actual C D.depth hξ D.hist D.step D.H D.nw D.time
    D.g₁ D.g₂ D.paths hpaths ht hp k hk hkP hK E continuous_id continuous_id).2

theorem envelope_eq (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) {t r p : ℝ}
    (ht : t∈I) (hr : r∈Ioo lo hi) (hp : 10≤p) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let Ipos := fisher C depth ξ hist step
    envelopeENN C Λ Ipos ((t,r),p)=H C Λ Ipos t r p := by
  let Λ := phaseLaw C.frame depth ξ hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let Ipos := fisher C depth ξ hist step
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hr
  let D : Inputs d := ⟨C,depth,ξ,hist,step,C.H-1+1,VisitTerminalAllLabels.size C.p (C.H-1),
    0,g,0,VisitTerminalAllLabels.paths C.p (C.H-1)⟩
  have hD : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  have hrs : r∈S := hg ▸ VisitGaussianDirection.sampleLength_small g 0
  have hCost := cost_read D hξ hD ht hp
  change pricedRead (grid:=C.p) C.H Λ (sampleLength (1/16) g 0) p (cost C t)=_ at hCost
  rw [hg] at hCost
  change envelopeENN C Λ Ipos ((t,r),p)=H C Λ Ipos t r p
  rw [envelopeENN,lag_fixed C Λ ht hrs hp,weight_fixed C Λ ht hrs hp,hCost]
  rfl

theorem terminal :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ),
      let Λ := phaseLaw C.frame depth ξ hist (step+1)
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
      let Ipos := fisher C depth ξ hist step
      let K := Data.excess Λ (heatLaw (V0808OldPositionFisher.prior C) 1)
      ∀ᵐ z ∂sampledMeasure d step,∀ p∈Ioc (endPoint C.L) (endPoint C.L+2),
        V0808DirectT4OuterDeltaSample.cost C Λ (z,p)≤(2:ℝ)^(20*(C.L:ℝ))*cap Ipos K ∧
        envelope C Λ Ipos (z,p)+(2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*cap Ipos K := by
  obtain ⟨A,hA⟩ := V0808TimeTerminalSampled.actual
  refine ⟨A,?_⟩
  intro d C hC i a u depth ξ hξ hist step
  let Λ := phaseLaw C.frame depth ξ hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let Ipos := fisher C depth ξ hist step
  let K := Data.excess Λ (heatLaw (V0808OldPositionFisher.prior C) 1)
  change ∀ᵐ z ∂sampledMeasure d step,∀p∈Ioc (endPoint C.L) (endPoint C.L+2), _
  filter_upwards [hA C hC i a u depth hξ hist step,supported d step] with z hz hs
  intro p hp
  have hp₀ : 10≤p := by
    have h:=hp.1
    unfold endPoint at h
    linarith only [h,Nat.cast_nonneg (α:=ℝ) C.L]
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hs.2
  have hr : z.2∈S := hg ▸ VisitGaussianDirection.sampleLength_small g 0
  obtain ⟨hF,hG⟩ := hz p hp
  rcases z with ⟨t,r⟩
  change V0808DirectT4OuterDeltaSample.cost C Λ ((t,r),p)≤_ ∧ envelope C Λ Ipos ((t,r),p)+_≤_
  rw [V0808DirectT4OuterDeltaSample.cost,
    V0808DirectT4OuterDeltaSample.fixed_compact C Λ hs.1 hr hp₀,envelope,
    envelope_eq C depth hξ hist step hs.1 hs.2 hp₀]
  exact ⟨hF,hG⟩

theorem finite_body :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ),
      let Λ := phaseLaw C.frame depth ξ hist (step+1)
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
      let Ipos := fisher C depth ξ hist step
      (∫⁻ q,envelopeENN C Λ Ipos q ∂window C step)≠⊤ := by
  obtain ⟨A,hA⟩ := V0808TimeTerminalBody.original
  refine ⟨A,?_⟩
  intro d C hC i a u depth ξ hξ hist step
  let Λ := phaseLaw C.frame depth ξ hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let Ipos := fisher C depth ξ hist step
  let K := Data.excess Λ (heatLaw (V0808OldPositionFisher.prior C) 1)
  let B := ENNReal.ofReal (2*Ipos.toReal+(2*((C.q⁻¹)^660*(1+K.toReal))+(C.q⁻¹)^106*K.toReal))
  let μ := sampledMeasure d step
  let ρ := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure ρ := V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  let : IsFiniteMeasure (volume.restrict I : Measure ℝ) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure μ := by unfold μ sampledMeasure; infer_instance
  let : IsFiniteMeasure (μ.prod ρ) := inferInstance
  have hm := V0808DirectT4OuterHighSample.measurable_envelopeENN C step Λ Ipos
  have hAE : ∀ᵐ q ∂μ.prod ρ,envelopeENN C Λ Ipos q≤B := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm measurable_const)).2
    filter_upwards [hA C hC i a u depth hξ hist step,supported d step] with z hz hs
    filter_upwards [V0808OldBracketL1.support (C.L:ℝ)] with p hp
    rcases z with ⟨t,r⟩
    change envelopeENN C Λ Ipos ((t,r),p)≤B
    rw [envelope_eq C depth hξ hist step hs.1 hs.2 hp.1.le]
    exact hz p hp.1.le (by linarith only [hp.2])
  change (∫⁻ q,envelopeENN C Λ Ipos q ∂μ.prod ρ)≠⊤
  have hCap : (∫⁻ _ : P,B ∂μ.prod ρ)≠⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  exact ne_top_of_le_ne_top hCap (lintegral_mono_ae hAE)

end
end ColdStartV13.V0808DirectT4OuterInputs

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterInputs.envelope_eq
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterInputs.terminal
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterInputs.finite_body
