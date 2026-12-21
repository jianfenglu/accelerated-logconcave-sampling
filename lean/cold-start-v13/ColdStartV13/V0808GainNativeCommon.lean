import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHfull
import ColdStartV13.V0808OriginalGainTimeNative

/-! The measured full-tree proof now supplies hfull. Merge its uniform
coefficient with the independently proved all-path gain producer, and
feed the single common coefficient to the original V01.06/V01.07 receiver. -/
namespace ColdStartV13.V0808GainNativeCommon
open Set MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitLengthDensity (law)
open VisitLengthOmega (omega)
open VisitActualGainTimeAbsorb (scale)
open Precision (steps)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastLengths pastKernel_eq_frozenPhase)
open V0106PrefixReceiver (Hist n theta M T)
open V0106EndToEndReceiver (admissible)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainTimeSharedCoefficient (QEnvelope shared)
open V0808TimeOriginalPrefix (F C₀)
open V0808GainStarNormalPoly (coefficient)
open V0808OldPositionFisher (prior)
noncomputable section

/-- The maximum of the two genuine gain tariffs is still one fixed
q-polynomial times √a; their monotone handoff does not resize either
signed bound. -/
theorem merged_envelope (g f : ∀ {d : ℕ}, Data d→ℝ)
    (ok : ∀ {d : ℕ}, Data d→Prop) (hg : QEnvelope g ok) (hf : QEnvelope f ok) :
    QEnvelope (fun C=>shared (g C) (f C)) ok := by
  obtain ⟨Ng,mg,Dg,nDg,hg⟩ := hg
  obtain ⟨Nf,mf,Df,nDf,hf⟩ := hf
  refine ⟨max Ng Nf,max mg mf,Dg+Df,add_nonneg nDg nDf,?_⟩
  intro d C hA hOk
  have hq : 1≤C.q⁻¹ :=
    (by norm_num : (1:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)
  have hpowg : C.q⁻¹^mg ≤ C.q⁻¹^(max mg mf) := pow_le_pow_right₀ hq (le_max_left _ _)
  have hpowf : C.q⁻¹^mf ≤ C.q⁻¹^(max mg mf) := pow_le_pow_right₀ hq (le_max_right _ _)
  have hD (D : ℝ) (q : ℕ) (hD : D≤Dg+Df) (hq' : C.q⁻¹^q≤C.q⁻¹^(max mg mf)) :
      D*C.q⁻¹^q*Real.sqrt C.a ≤ (Dg+Df)*C.q⁻¹^(max mg mf)*Real.sqrt C.a :=
    mul_le_mul_of_nonneg_right (mul_le_mul hD hq' (pow_nonneg (zero_le_one.trans hq) _)
      (add_nonneg nDg nDf)) (Real.sqrt_nonneg _)
  unfold shared
  exact max_le (mul_nonneg (mul_nonneg (add_nonneg nDg nDf) (pow_nonneg (zero_le_one.trans hq) _))
    (Real.sqrt_nonneg _))
    (max_le ((hg C ((le_max_left _ _).trans hA) hOk).trans (hD Dg mg (le_add_of_nonneg_right nDf) hpowg))
      ((hf C ((le_max_right _ _).trans hA) hOk).trans (hD Df mf (le_add_of_nonneg_left nDg) hpowf)))

/-! The analytical #7 producer enters with the original chronological all-path inequality. The #8 input is no longer a premise. -/
set_option maxHeartbeats 1200000 in
theorem actual (gain : ∀ {d : ℕ}, Data d→ℝ)
    (hEnvelope : QEnvelope gain admissible)
    (hChronological : ∃ A : ℕ,∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d),
      A≤C.A → admissible C → ∀ (hist : Hist) (step : ℕ),
      step+1<steps C.A C.k C.s C.κ →
      let D := V0808MixedT4WeightedQ.canonical C (n C) hist step 0 0 0
      let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
      letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
      let μ := law d (step+1)
      ∀ r : Path C,|(t₀ C r)^2*omega d (step+1) (Kpath C Λ r)-
          t₀ C r*(∫s,F D (t₀ C r) s-C₀ D ∂μ)|≤
        (1/4:ℝ)*M C hist (step+1)+gain C*T C hist (step+1)) :
    ∃ A : ℕ,0<ConditionDispatch.finalConstant A ∧ ∀ d : ℕ,V0107Main.NativeMain A d := by
  obtain ⟨K,Af,hFull⟩ := V0808GainStarHfull.actual
  obtain ⟨Ag,hGain⟩ := hChronological
  let both : ∀ {d : ℕ},Data d→ℝ := fun C=>shared (gain C) (coefficient K C)
  have env : QEnvelope both admissible :=
    merged_envelope gain (coefficient K) admissible hEnvelope (V0808GainStarNormalPoly.envelope K admissible)
  refine V0808OriginalGainTimeNative.native both env ⟨max Ag Af,?_⟩
  intro d _ C hA hAdm hist step hs D Λ μ
  have hg := hGain C ((le_max_left _ _).trans hA) hAdm hist step hs
  have hf := hFull C ((le_max_right _ _).trans hA) hAdm hist step
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hKL := V0808GainOldEntropy.actual C.frame (n C) hξ hist step (prior C)
  have hOld : V0106PrefixReceiver.h C (step+1) (pastLengths (step+1) hist)≠⊤ := by
    unfold V0106PrefixReceiver.h KineticActualHistoryAveraging.sourcePhaseEntropy
    rw [pastKernel_eq_frozenPhase C.frame (n C) (theta C) (step+1) hist,
      ←V0808OriginalGainTimeBudget.target C]
    exact hKL
  have nT := V0808OriginalGainTimeBudget.stock_nonneg C hist (step+1) hOld
  have hG : gain C≤both C := V0808GainTimeSharedCoefficient.gain_le _ _
  have hF : coefficient K C≤both C := V0808GainTimeSharedCoefficient.time_le _ _
  have hGainBoth (r : Path C) :
      |(t₀ C r)^2*omega d (step+1) (Kpath C Λ r) -
        t₀ C r*(∫s,F D (t₀ C r) s-C₀ D ∂μ)|≤
        (1/4:ℝ)*M C hist (step+1)+both C*T C hist (step+1) :=
    (hg r).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG nT))
  exact ⟨hGainBoth,hf.trans (mul_le_mul_of_nonneg_right hF nT)⟩

end
end ColdStartV13.V0808GainNativeCommon
#assert_standard_axioms ColdStartV13.V0808GainNativeCommon.actual
