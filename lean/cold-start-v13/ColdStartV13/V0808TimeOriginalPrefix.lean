import ColdStartV13.V0808TimeOriginalLeadingMean
import ColdStartV13.V0808TimeOriginalAnchor
import ColdStartV13.V0808TimeOriginalReceiver
import ColdStartV13.V0808BracketWeakFTC

/-! The all-prefix identity on each original sampled positive-history
length. The finite-precision functions retain their classical interior
derivatives. Only after their genuine joint L¹ bill is proved do we
average their FTC on the literal precision bracket. -/
namespace ColdStartV13.V0808TimeOriginalPrefix
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped Interval ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law lo hi)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitPathComparisonScalar (timeAvg)
open ColdStartV13.VisitControllerWindowFTC (onPair Window)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw_hasMoment)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808DirectScalarAbsorption (budget)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808TimeOriginalMixedWindow (actualError leading old fisherRead)
open ColdStartV13.V0808TimeOriginalLeadingMean (K weighted_eq)
open ColdStartV13.V0808TimeOriginalReceiver (error)
noncomputable section
variable {d : ℕ}
local notation "I" => Icc (0:ℝ) (1/2)
local notation "W" => Ioo (0:ℝ) (1/2)
local notation "τ" => V0808BracketWeakFTC.time (1/2)
local notation "Q" => (ℝ×ℝ)×ℝ

def F (D : Inputs d) (t s : ℝ) : ℝ :=
  ∫ p,V0808TimeSampledLiteralRate.mean D D.count (t,(s,p)) ∂bracketMeasure D.C.L

def C₀ (D : Inputs d) : ℝ :=
  ∫ p,V0808OldBracketL1.mean D.C D.depth D.ξ D.hist D.step p ∂bracketMeasure D.C.L

def rate (D : Inputs d) (s : ℝ) (z : ℝ×ℝ) : ℝ :=
  V0808TimeSampledLiteralRate.rate D D.count (z.1,(s,z.2))

private theorem joint_sections (D : Inputs d) (f : Q→ℝ)
    (hf : Integrable f (window D.C D.step)) :
    ∀ᵐ s ∂law d D.step,Integrable (fun z : ℝ×ℝ=>f ((z.1,s),z.2))
      (Measure.prod τ (bracketMeasure D.C.L)) := by
  let σ := law d D.step
  let π := bracketMeasure (D.C.L:ℝ)
  let : SFinite π := by unfold π bracketMeasure; infer_instance
  have hR : τ=(volume : Measure ℝ).restrict I := by
    unfold V0808BracketWeakFTC.time
    exact MeasureTheory.restrict_Ioc_eq_restrict_Icc
  have hP : MeasurePreserving (Prod.map (Prod.swap : ℝ×ℝ→ℝ×ℝ) (id : ℝ→ℝ))
      ((σ.prod τ).prod π) ((Measure.prod τ σ).prod π) :=
    (Measure.measurePreserving_swap (μ:=σ) (ν:=τ)).prod (MeasurePreserving.id π)
  have hf' : Integrable f ((Measure.prod τ σ).prod π) := by rw [hR]; exact hf
  have h := (measurePreserving_prodAssoc σ τ π).symm.integrable_comp_of_integrable
    (hP.integrable_comp_of_integrable hf')
  exact h.prod_right_ae

private theorem p_support (C : Data d) :
    ∀ᵐ p ∂bracketMeasure C.L,10≤p := by
  have h : ∀ᵐ p ∂bracketMeasure C.L,p∈Ioc (10:ℝ) (endPoint (C.L:ℝ)) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  exact h.mono (fun _ hp=>hp.1.le)

private theorem realized (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) {s : ℝ} (hs : s∈Ioo lo hi) :
    let D := canonical C depth hist step time 0 0
    ∀ᵐ p ∂bracketMeasure C.L,
      ContinuousOn (fun t=>V0808TimeSampledLiteralRate.mean D D.count (t,(s,p))) I ∧
      (V0808TimeSampledLiteralRate.mean D D.count (0,(s,p))=
        V0808OldBracketL1.mean C depth D.ξ hist step p) ∧
      ∀ t∈W,HasDerivAt (fun r=>V0808TimeSampledLiteralRate.mean D D.count (r,(s,p)))
        (rate D s (t,p)) t := by
  intro D
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hs
  let D₁ := canonical C depth hist step time g 0
  have hN : D.count=D₁.count := by
    simp only [Inputs.count,VisitActualMixedGainTape.paddedRows_length,D,D₁,canonical]
  have mEq : V0808TimeSampledLiteralRate.mean D D.count=
      V0808TimeSampledLiteralRate.mean D₁ D₁.count := by
    calc
      _ = V0808TimeSampledLiteralRate.mean D D₁.count :=
        congrArg (fun m=>V0808TimeSampledLiteralRate.mean D m) hN
      _ = _ := rfl
  have hRate : rate D s=rate D₁ s := by
    unfold rate V0808TimeSampledLiteralRate.rate
    rw [mEq]
  have hξ : 0<D₁.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hpath : Function.Injective D₁.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  obtain ⟨e,he⟩ := V0808ClosedNativeChart.smooth (n:=D₁.count) C
  filter_upwards [p_support C] with p hp
  have hM (t : ℝ) := V0808TimeSampledLiteralRate.fixed_mean D₁ (t:=t) (p:=p) hg
  have hF := V0808ClosedScheduledMean.actual C depth hξ hist step D₁.H D₁.nw time
    g 0 D₁.paths hpath D₁.reduction (fun i=>(D₁.reduction_bounds i).1)
    (fun i=>(D₁.reduction_bounds i).2) hp
  rw [mEq,hRate]
  refine ⟨hF.1.congr (fun t _=>hM t), (hM 0).trans hF.2.1,?_⟩
  intro t ht
  change HasDerivAt (fun r=>V0808TimeSampledLiteralRate.mean D₁ D₁.count (r,(s,p)))
    (V0808TimeSampledLiteralRate.rate D₁ D₁.count (t,(s,p))) t
  rw [V0808TimeSampledLiteralRate.on_original D₁ hξ hpath ht hp hs hg e he]
  exact V0808TimeSampledLiteralRate.fixed_derivative D₁ hξ hpath ht hp hg e he

set_option maxHeartbeats 1600000 in
/-- Exact port of the physical clock for scalar integration, including
the per-length genuine rate consumed by the signed readback. -/
theorem from_joint (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ) (step time : ℕ) :
    let D := canonical C depth hist step time 0 0
    Integrable (actualError D) (window C step) →
    Integrable (leading D) (window C step) →
    ∀ᵐ s ∂law d step,
      Integrable (rate D s) (Measure.prod τ (bracketMeasure C.L)) ∧
      (∀ᵐ t ∂τ,V0808BracketWeakFTC.rate (bracketMeasure C.L) (rate D s) t=
        s*K D t s+error D t s) ∧
      ∀ t∈I,F D t s-C₀ D=∫ r in (0:ℝ)..t,s*K D r s+error D r s := by
  intro D hE hL
  let π := bracketMeasure (C.L:ℝ)
  let : SFinite π := by unfold π bracketMeasure; infer_instance
  have hOld := V0808TimeOriginalAnchor.actual C depth
    (V0808DirectFourthWidth.actual_inputs C).2.1 hist step
  have hSupp := (ae_add_measure_iff.mp (V0903QuantitativeLengthRealize.support d step)).1
  filter_upwards [hSupp,length_support d step,joint_sections D _ hE,joint_sections D _ hL] with s hs hs' iE iL
  let M := fun t p=>V0808TimeSampledLiteralRate.mean D D.count (t,(s,p))
  let E := fun z : ℝ×ℝ=>actualError D ((z.1,s),z.2)
  let L := fun z : ℝ×ℝ=>leading D ((z.1,s),z.2)
  have hr_eq (z : ℝ×ℝ) : rate D s z=L z+E z := by
    unfold rate L E actualError
    ring
  have iR : Integrable (rate D s) (Measure.prod τ π) :=
    (iL.add iE).congr (ae_of_all _ (fun z=>(hr_eq z).symm))
  have hEq : ∀ᵐ t ∂τ,V0808BracketWeakFTC.rate π (rate D s) t=s*K D t s+error D t s := by
    have iLp : Integrable L (Measure.prod τ π) := iL
    have iEp : Integrable E (Measure.prod τ π) := iE
    filter_upwards [iLp.prod_right_ae,iEp.prod_right_ae] with t hLx hEx
    have hL' : Integrable (fun p=>L (t,p)) π := hLx
    have hE' : Integrable (fun p=>E (t,p)) π := hEx
    unfold V0808BracketWeakFTC.rate
    simp_rw [hr_eq]
    rw [integral_add hL' hE']
    exact congrArg (fun r=>r+error D t s) (weighted_eq D hs' t)
  have hClosed := realized C depth hist step time hs
  have hM₀ : M 0=ᵐ[π] V0808OldBracketL1.mean C depth D.ξ hist step :=
    hClosed.mono (fun _ h=>h.2.1)
  have iM₀ : Integrable (M 0) π := hOld.congr hM₀.symm
  have hFTC := V0808BracketWeakFTC.fibre_prefix π M (rate D s) iR
    (hClosed.mono (fun _ h=>⟨h.1,h.2.2⟩))
  refine ⟨iR,hEq,?_⟩
  intro t ht
  have hAvg := (V0808BracketWeakFTC.average_prefix π M (rate D s) iM₀ iR hFTC ht).2
  unfold V0808BracketWeakFTC.average at hAvg
  rw [integral_congr_ae hM₀] at hAvg
  change F D t s=C₀ D+_ at hAvg
  have hsub : (volume : Measure ℝ).restrict (Ioc 0 t)≤τ :=
    Measure.restrict_mono_set _ (fun _ hv=>⟨hv.1,hv.2.trans ht.2⟩)
  have hInt : (∫ r in (0:ℝ)..t,V0808BracketWeakFTC.rate π (rate D s) r)=
      ∫ r in (0:ℝ)..t,s*K D r s+error D r s := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae ((Measure.absolutelyContinuous_of_le hsub).ae_le hEq)
  linarith only [hAvg,hInt]

set_option maxHeartbeats 1100000 in
theorem actual :
    ∃ Amin B : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (u : C.ClockChoice)
      (depth : ℕ) (hist : ℕ→ℝ×ℝ) (step time : ℕ),
    let D := canonical C depth hist step time 0 0
    let Λ := old D
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
    let T := budget C step Λ (heatLaw (prior C) 1) (fisherRead D)
    (∀ᵐ s ∂law d step,
      Integrable (rate D s) (Measure.prod τ (bracketMeasure C.L)) ∧
      (∀ᵐ t ∂τ,V0808BracketWeakFTC.rate (bracketMeasure C.L) (rate D s) t=
        s*K D t s+error D t s) ∧
      ∀ t∈I,F D t s-C₀ D=∫ r in (0:ℝ)..t,s*K D r s+error D r s) ∧
    (∀ᵐ s ∂law d step,∀t∈I,0≤s*K D t s) ∧
    Integrable (onPair (fun t s=>s*K D t s)) (Window (law d step) (1/2)) ∧
    Integrable (onPair (error D)) (Window (law d step) (1/2)) ∧
    timeAvg (law d step) (1/2) (fun t s=>s*K D t s)=
      (written C step u Λ (zeroLocal C.p C.H)).toReal ∧
    timeAvg (law d step) (1/2) (fun t s=>|error D t s|)≤
      V0808TimeOriginalPriceScalars.price (B:ℝ) C.q*Real.sqrt C.a*
        (T.toReal+timeAvg (law d step) (1/2) (fun t s=>s*K D t s)) := by
  obtain ⟨A,B,h⟩ := V0808TimeOriginalEnd.actual
  refine ⟨A,B,?_⟩
  intro d C hA i a u depth hist step time D Λ T
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw _ _
  have hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ :=
    V0808GainOldEntropy.actual C.frame depth (V0808DirectFourthWidth.actual_inputs C).2.1 hist step (prior C)
  obtain ⟨iL,iK,hPos,hB⟩ := V0808TimeOriginalLeadingMean.actual D u ν hKL
  obtain ⟨iE,hE⟩ := h C hA i a u depth hist step time
  obtain ⟨iH,hH⟩ := V0808TimeOriginalReceiver.from_joint D iE
  refine ⟨from_joint C depth hist step time iE iL,hPos,iK,iH,hB,?_⟩
  have hB' : (timeAvg (law d step) (1/2) (fun t s=>s*K D t s)) =
      (written C step u Λ (zeroLocal C.p C.H)).toReal := hB
  rw [hB']
  exact hH.trans hE

end
end ColdStartV13.V0808TimeOriginalPrefix
#assert_standard_axioms ColdStartV13.V0808TimeOriginalPrefix.from_joint
#assert_standard_axioms ColdStartV13.V0808TimeOriginalPrefix.actual
