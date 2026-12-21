import ColdStartV13.V0808SignedQClockLiteral
import ColdStartV13.V0808SignedQTimeAverage
import ColdStartV13.V0808TimeOriginalHistoryIndex

/-! Positive-history signed Q on the very rate used in the original
prefix proof. Length realization is used only inside a fixed fibre;
neither the length distribution nor the physical phase is redefined. -/
namespace ColdStartV13.V0808SignedQOriginalPrefix
open Set Filter MeasureTheory ProbabilityTheory
open scoped Interval
open ClockScheduledHstarPrice (Data)
open ClockScheduledTableAddresses (Root Prefix)
open V0106PrefixReceiver (Hist n theta)
open VisitEdropInitialSignedSetup (Setup)
open VisitArrayConditioning (Space)
open VisitLengthDensity (law lo hi)
open VisitOuterArithmetic (sampleLength)
open OuterTableColumns (bracketMeasure)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitPrecisionAverage (endPoint)
open VisitPathComparisonScalar (timeAvg massMismatch)
open VisitController (gridN)
open VisitControllerWindowFTC (Window onPair)
open V0808MixedT4WeightedQ (canonical)
open V0808InitialHeldScheduledCEFace (Inputs)
open V0808TimeOriginalPrefix (F C₀ rate)
open V0808TimeOriginalLeadingMean (K)
open V0808TimeOriginalReceiver (error)
open V0808DirectScalarAbsorption (budget)
open V0808TimeOriginalMixedWindow (fisherRead)
open V0808DirectLeadingWindow (written)
open V0808InitialHEBRootProduct (zeroLocal)
open V0808OldPositionFisher (prior)
open HeatTail (heatLaw)
noncomputable section
variable {d : ℕ}
local notation "I" => Icc (0:ℝ) (1/2)
local notation "τ" => V0808BracketWeakFTC.time (1/2)
local notation "wt" => V0808FejerBracketSwap.weight

private theorem legal_precision (C : Data d) : ∀ᵐ p ∂bracketMeasure C.L,10≤p := by
  have hp : ∀ᵐ p ∂bracketMeasure C.L,p∈Ioc (10:ℝ) (endPoint (C.L:ℝ)) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  exact hp.mono (fun _ h=>h.1.le)

private theorem interior_time : ∀ᵐ t ∂τ,t∈Ioo (0:ℝ) (1/2) := by
  unfold V0808BracketWeakFTC.time
  rw [←restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

set_option maxHeartbeats 1000000 in
private theorem positive_read (C : Data d) (hist : Hist) (step time : ℕ) :
    let D₀ := canonical C (n C) hist step time 0 0
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    ∀ᵐ s ∂law d (step+1),∀ᵐ p ∂bracketMeasure C.L,
      VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ (s,p)=
        s*(∫ t in (0:ℝ)..(1/2),wt C.p t*rate D₀ s (t,p)) := by
  intro D₀ Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  have hLength : ∀ᵐ s ∂law d (step+1),s∈Ioo lo hi :=
    (ae_add_measure_iff.mp (V0903QuantitativeLengthRealize.support d (step+1))).1
  filter_upwards [hLength] with s hs
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hs
  let D := canonical C (n C) hist step time g 0
  obtain ⟨e,he⟩ := V0808ClosedNativeChart.smooth (n:=D.count) C
  have hCount : D₀.count=D.count := by
    simp only [Inputs.count,VisitActualMixedGainTape.paddedRows_length,D₀,D,canonical]
  have hMean : V0808TimeSampledLiteralRate.mean D₀ D₀.count=
      V0808TimeSampledLiteralRate.mean D D.count := by
    calc
      _ = V0808TimeSampledLiteralRate.mean D₀ D.count :=
        congrArg (fun m=>V0808TimeSampledLiteralRate.mean D₀ m) hCount
      _ = _ := rfl
  have hRate : rate D₀ s=rate D s := by
    unfold rate V0808TimeSampledLiteralRate.rate
    rw [hMean]
  have hξ : 0<theta C := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hpaths : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (n C)
  filter_upwards [legal_precision C] with p hp
  let q : Setup d (n C) := ⟨C,n C,theta C,hist,step,time,g,0,p⟩
  let R := V0808ScheduledLiteralRate.literal D.C D.depth D.ξ D.hist D.step D.H
    D.nw D.time D.g₁ D.g₂ D.paths D.reduction e
  have hChart : ∀t∈Ioo (0:ℝ) (1/2),∀ y,e t y=q.chart (t,y) :=
    fun t ht=>(he t ⟨ht.1.le,ht.2.le⟩).1
  have hQ : VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ
      (sampleLength (1/16) g 0,p)=
      sampleLength (1/16) g 0*(∫ t in (0:ℝ)..(1/2),wt C.p t*R (t,p)) :=
    V0808SignedQClockLiteral.actual q hξ hp e hChart
  rw [hg] at hQ
  rw [hRate]
  refine hQ.trans (congrArg (fun z : ℝ=>s*z) ?_)
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
  apply integral_congr_ae
  filter_upwards [interior_time] with t ht
  have htRate : rate D s (t,p)=R (t,p) :=
    V0808TimeSampledLiteralRate.on_original D hξ hpaths ht hp hs hg e he
  exact congrArg (fun z : ℝ=>wt C.p t*z) htRate.symm

set_option maxHeartbeats 900000 in
/-- Exact controller prefix and the signed original Q, using the same
F, curvature, error, and dimension-independent price witness. -/
theorem actual :
    ∃ Amin B : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (u : C.ClockChoice)
      (hist : Hist) (step time : ℕ),
    let D := canonical C (n C) hist step time 0 0
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let T := budget C step Λ (heatLaw (prior C) 1) (fisherRead D)
    let μ := law d (step+1)
    (∀ᵐ s ∂μ,∀t∈I,F D t s-C₀ D=∫ r in (0:ℝ)..t,s*K D r s+error D r s) ∧
    (∀ᵐ s ∂μ,∀t∈I,0≤s*K D t s) ∧
    Integrable (onPair (fun t s=>s*K D t s)) (Window μ (1/2)) ∧
    Integrable (onPair (error D)) (Window μ (1/2)) ∧
    timeAvg μ (1/2) (fun t s=>s*K D t s)=(written C step u Λ (zeroLocal C.p C.H)).toReal ∧
    timeAvg μ (1/2) (fun t s=>|error D t s|)≤
      V0808TimeOriginalPriceScalars.price (B:ℝ) C.q*Real.sqrt C.a*
        (T.toReal+timeAvg μ (1/2) (fun t s=>s*K D t s)) ∧
    V0106PreparedAggregate.root C hist (step+1)=
      timeAvg μ (1/2) (fun t s=>s*massMismatch
        (VisitActualFejerDiscrepancy.ν (gridN C.p)) t*(s*K D t s+error D t s)) := by
  obtain ⟨A,B,H⟩ := V0808TimeOriginalHistoryIndex.actual
  refine ⟨A,B,?_⟩
  intro d C hAC i a u hist step time D Λ T μ
  obtain ⟨hTape,hPos,hK,hE,hBill,hCost⟩ := H C hAC i a u (n C) hist step time
  have hWatch := hTape.mono (fun _ h=>h.1)
  have hRate := hTape.mono (fun _ h=>h.2.1)
  have hPrefix := hTape.mono (fun _ h=>h.2.2)
  have hSigned := V0808SignedQTimeAverage.readback C hist (step+1)
    (rate D) (K D) (error D) hWatch (positive_read C hist step time) hRate
  exact ⟨hPrefix,hPos,hK,hE,hBill,hCost,hSigned⟩

end
end ColdStartV13.V0808SignedQOriginalPrefix
#assert_standard_axioms ColdStartV13.V0808SignedQOriginalPrefix.actual
