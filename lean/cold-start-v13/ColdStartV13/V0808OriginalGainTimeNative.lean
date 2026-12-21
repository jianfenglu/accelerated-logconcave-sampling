import ColdStartV13.V0808OriginalTimePriceEnvelope
import ColdStartV13.V0808OriginalGainTimeSeedBill
import ColdStartV13.V0808SignedQOriginalPrefix
import ColdStartV13.V0808OriginalDeltaRead
import ColdStartV13.V0808ActualGainTimePrefix
import ColdStartV13.V0808GainTimeSharedCoefficient
import ColdStartV13.V0106GainTimeCompletion

/-! Consumption only. The remaining analytic inputs are the all-path
gain inequality and the true full-tree versus star increment inequality.
The time primitive, signed Q, finite budget, true maximum and seed are
read from their original providers; no replacement observable is chosen. -/
namespace ColdStartV13.V0808OriginalGainTimeNative
open Set MeasureTheory ProbabilityTheory
open scoped Interval ENNReal
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open ClockScheduledTableAddresses (Root Prefix)
open Precision (steps)
open V0106PrefixReceiver (Hist n theta T M alpha maxExtended p Stock GainTimeBill)
open V0106EndToEndReceiver (admissible GainTime)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastLengths)
open VisitLengthDensity (law)
open VisitLengthOmega (omega)
open VisitController (gridN firstRoot firstRoot_interior rootIndices)
open VisitPathComparisonScalar (timeAvg massMismatch)
open VisitActualGainTimeAbsorb (scale)
open VisitActualFejerDiscrepancy (ν)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainTimeSharedCoefficient (QEnvelope shared)
open V0808MixedT4WeightedQ (canonical)
open V0808TimeOriginalPrefix (F C₀)
open V0808TimeOriginalLeadingMean (K)
open V0808TimeOriginalReceiver (error)
open V0808TimeOriginalMixedWindow (fisherRead)
open V0808TimeOriginalPriceScalars (price)
open V0808DirectScalarAbsorption (budget)
open V0808OldPositionFisher (prior)
open HeatTail (heatLaw)
open V0106SharedMeasuredEndpoint (fullPair delta)
noncomputable section

private def origin {d : ℕ} (C : Data d) : Root C.p :=
  ⟨firstRoot C.p,by
    unfold rootIndices
    exact List.mem_filter.mpr ⟨by simp,decide_eq_true (firstRoot_interior C.p1)⟩⟩

private def basePrefix {d : ℕ} (C : Data d) : Prefix C.p C.H :=
  ⟨⟨0,by have hh := C.k16; unfold Data.H; omega⟩,Fin.elim0⟩

private def zeroClock {d : ℕ} (C : Data d) : C.ClockChoice :=
  fun _ _=>⟨0,by norm_num⟩

set_option maxHeartbeats 1200000 in
/-- On the same data, take the proved original signed time rate, the
already-calibrated stock, and precisely the two outstanding gain-side
inequalities. The full-tree input is stated for the original increment
(the old anchor difference is not erased). The coefficient in all final
prices is the same max of the gain and original time coefficients. -/
theorem native (gain : ∀ {d : ℕ}, Data d → ℝ)
    (hGainEnvelope : QEnvelope gain admissible)
    (hAnalytic : ∃ Ng : ℕ,∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d),
      Ng≤C.A → admissible C → ∀ (hist : Hist) (step : ℕ),
      step+1 < steps C.A C.k C.s C.κ →
      let D := canonical C (n C) hist step 0 0 0
      let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
      let μ := law d (step+1)
      (∀ r : Path C,|(t₀ C r)^2*omega d (step+1) (Kpath C Λ r) -
        t₀ C r*(∫s,F D (t₀ C r) s-C₀ D ∂μ)| ≤
          (1/4:ℝ)*M C hist (step+1)+gain C*T C hist (step+1)) ∧
      |delta C hist (step+1)-(∫s,F D (1/2) s-C₀ D ∂μ)| ≤ gain C*T C hist (step+1)) :
    ∃ A : ℕ, 0 < ConditionDispatch.finalConstant A ∧ ∀ d : ℕ, V0107Main.NativeMain A d := by
  obtain ⟨Nt,B,hTime⟩ := V0808SignedQOriginalPrefix.actual
  obtain ⟨Nd,hDelta⟩ := V0808OriginalDeltaRead.actual
  obtain ⟨Ng,hAnalytic⟩ := hAnalytic
  let gTime : ∀ {d : ℕ}, Data d → ℝ := fun C=>price (B:ℝ) C.q*Real.sqrt C.a
  let eta : ∀ {d : ℕ}, Data d → ℝ := fun C=>shared (gain C) (gTime C)
  have hEtaSmall : ∃ N : ℕ,∀ {d : ℕ} (C : Data d), N≤C.A → admissible C →
      6*eta C≤1/33554432 :=
    V0808GainTimeSharedCoefficient.small gain gTime admissible hGainEnvelope (V0808OriginalTimePriceEnvelope.actual B)
  obtain ⟨Ns,hSmall⟩ := hEtaSmall
  refine V0106GainTimeCompletion.native_of_original_gain eta ⟨Ns,hSmall⟩ ?_
  intro B₀
  refine ⟨max (max Nt Nd) (max Ng Ns),?_⟩
  intro d _ C hA hAdm priorP hist j hj stock
  let : IsProbabilityMeasure (V0106PrefixReceiver.prior C) := priorP
  have hNt := ((le_max_left Nt Nd).trans (le_max_left (max Nt Nd) (max Ng Ns))).trans hA
  have hNd := ((le_max_right Nt Nd).trans (le_max_left (max Nt Nd) (max Ng Ns))).trans hA
  have hNg := ((le_max_left Ng Ns).trans (le_max_right (max Nt Nd) (max Ng Ns))).trans hA
  have hNs := ((le_max_right Ng Ns).trans (le_max_right (max Nt Nd) (max Ng Ns))).trans hA
  have hEta : 0≤eta C := V0808GainTimeSharedCoefficient.nonneg _ _
  cases j with
  | zero => exact V0808OriginalGainTimeSeedBill.actual C hist B₀ eta hEta stock.oldFinite
  | succ step =>
    let D := canonical C (n C) hist step 0 0 0
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let μ := law d (step+1)
    let Cfull (s : ℝ) := fullPair C hist (step+1) s - p C (step+1) (pastLengths (step+1) hist) + C₀ D
    have hD : (∫s,Cfull s-C₀ D ∂μ)=delta C hist (step+1) := by
      simpa only [Cfull,add_sub_cancel_right] using hDelta C hNd hAdm hist (step+1)
    have hBudget : (budget C step Λ (heatLaw (prior C) 1) (fisherRead D)).toReal=T C hist (step+1) :=
      (V0808OriginalGainTimeBudget.actual C hist step stock.oldFinite stock.maximumFinite).2
    have hT := V0808OriginalGainTimeBudget.stock_nonneg C hist (step+1) stock.oldFinite
    obtain ⟨hP,hKpos,hK,hE,_,hErr,hQ⟩ :=
      hTime C hNt (origin C) (basePrefix C) (zeroClock C) hist step 0
    change timeAvg μ (1/2) (fun t s=>|error D t s|)≤
      gTime C*((budget C step Λ (heatLaw (prior C) 1) (fisherRead D)).toReal+
        timeAvg μ (1/2) (fun t s=>s*K D t s)) at hErr
    rw [hBudget] at hErr
    have hB : 0≤timeAvg μ (1/2) (fun t s=>s*K D t s) := by
      unfold timeAvg
      apply integral_nonneg_of_ae
      filter_upwards [hKpos] with s hs
      exact intervalIntegral.integral_nonneg (by norm_num) hs
    obtain ⟨hPath,hSup,hSupEq⟩ :=
      V0808GainMaximumReadback.actual C (step+1) Λ stock.maximumFinite
    have hM : sSup (range (fun r : Path C=>(t₀ C r)^2*omega d (step+1) (Kpath C Λ r))) =
        M C hist (step+1) := hSupEq
    obtain ⟨hGain,hFull⟩ := hAnalytic C hNg hAdm hist step hj
    have hG : gain C≤eta C := V0808GainTimeSharedCoefficient.gain_le _ _
    have hEt : gTime C≤eta C := V0808GainTimeSharedCoefficient.time_le _ _
    have hSmallC : 6*eta C≤1/33554432 := hSmall C hNs hAdm
    obtain ⟨_,hTiny,hAngle⟩ :=
      V0808GainTimeSharedCoefficient.path_conditions (θ:=(1/4:ℝ)) le_rfl hSmallC
    have hGainEta (r : Path C) :
        |(t₀ C r)^2*omega d (step+1) (Kpath C Λ r) -
          t₀ C r*(∫s,F D (t₀ C r) s-C₀ D ∂μ)| ≤
          (1/4:ℝ)*sSup (range (fun x : Path C=>(t₀ C x)^2*omega d (step+1) (Kpath C Λ x)))+
            eta C*T C hist (step+1) := by
      rw [hM]
      exact (hGain r).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG hT))
    have hRecv := V0808ActualGainTimePrefix.actual d (step+1) (gridN C.p)
      (V0808OriginalGainTimeBudget.grid_pos C) (t₀ C) (Kpath C Λ) (F D) (K D) (error D) Cfull
      (C₀ D) (T C hist (step+1)) (1/4) (eta C) hT hEta hTiny hAngle
      (V0808OriginalGainTimeBudget.time_mem C) hP hKpos hK hE hPath hSup
      hGainEta
      (by rw [hD]; exact hFull.trans (mul_le_mul_of_nonneg_right hG hT))
      (hErr.trans (mul_le_mul_of_nonneg_right hEt (add_nonneg hT hB)))
    have hFinal : scale (gridN C.p)*(∫s,Cfull s-C₀ D ∂μ)-
        timeAvg μ (1/2) (fun t s=>s*massMismatch (ν (gridN C.p)) t*(s*K D t s+error D t s)) ≥
        scale (gridN C.p)*
          sSup (range (fun r : Path C=>(t₀ C r)^2*omega d (step+1) (Kpath C Λ r)))/2 -
        6*scale (gridN C.p)*eta C*T C hist (step+1) := hRecv.2
    change V0106PreparedAggregate.root C hist (step+1)=
      timeAvg μ (1/2) (fun t s=>s*massMismatch (ν (gridN C.p)) t*(s*K D t s+error D t s)) at hQ
    rw [hD,←hQ,hM,V0808OriginalGainTimeBudget.alpha_read] at hFinal
    exact hFinal

end
end ColdStartV13.V0808OriginalGainTimeNative
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeNative.native
