import ColdStartV13.V0808TimeOriginalPrefix
import ColdStartV13.V0903QuantitativeScalarLength

/-! Readback uses the physical history index j, while the source of a
positive-history clock uses its predecessor jstep. The two sampled
length measures are exactly the same proved scalar distribution. This
does not change the phase, the measured primitive, or either bill. -/
namespace ColdStartV13.V0808TimeOriginalHistoryIndex
open Set MeasureTheory ProbabilityTheory
open scoped Interval
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitPathComparisonScalar (timeAvg)
open ColdStartV13.VisitControllerWindowFTC (onPair Window)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw_hasMoment)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808DirectScalarAbsorption (budget)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808TimeOriginalMixedWindow (old fisherRead)
open ColdStartV13.V0808TimeOriginalLeadingMean (K)
open ColdStartV13.V0808TimeOriginalReceiver (error)
open ColdStartV13.V0808TimeOriginalPrefix (F C₀ rate)
noncomputable section
local notation "I" => Icc (0:ℝ) (1/2)
local notation "τ" => V0808BracketWeakFTC.time (1/2)

theorem same_length (d j k : ℕ) : law d j=law d k :=
  (V0903QuantitativeScalarLength.actual d j).trans (V0903QuantitativeScalarLength.actual d k).symm

theorem actual :
    ∃ Amin B : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (u : C.ClockChoice)
      (depth : ℕ) (hist : ℕ→ℝ×ℝ) (step time : ℕ),
    let D := canonical C depth hist step time 0 0
    let Λ := old D
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
    let T := budget C step Λ (heatLaw (prior C) 1) (fisherRead D)
    let μ := law d (step+1)
    (∀ᵐ s ∂μ,
      Integrable (rate D s) (Measure.prod τ (bracketMeasure C.L)) ∧
      (∀ᵐ t ∂τ,V0808BracketWeakFTC.rate (bracketMeasure C.L) (rate D s) t=
        s*K D t s+error D t s) ∧
      ∀ t∈I,F D t s-C₀ D=∫ r in (0:ℝ)..t,s*K D r s+error D r s) ∧
    (∀ᵐ s ∂μ,∀t∈I,0≤s*K D t s) ∧
    Integrable (onPair (fun t s=>s*K D t s)) (Window μ (1/2)) ∧
    Integrable (onPair (error D)) (Window μ (1/2)) ∧
    timeAvg μ (1/2) (fun t s=>s*K D t s)=(written C step u Λ (zeroLocal C.p C.H)).toReal ∧
    timeAvg μ (1/2) (fun t s=>|error D t s|)≤
      V0808TimeOriginalPriceScalars.price (B:ℝ) C.q*Real.sqrt C.a*
        (T.toReal+timeAvg μ (1/2) (fun t s=>s*K D t s)) := by
  obtain ⟨A,B,h⟩ := V0808TimeOriginalPrefix.actual
  refine ⟨A,B,?_⟩
  intro d C hA i a u depth hist step time D Λ T μ
  have hμ : μ=law d step := same_length d (step+1) step
  rw [hμ]
  exact h C hA i a u depth hist step time

end
end ColdStartV13.V0808TimeOriginalHistoryIndex
#assert_standard_axioms ColdStartV13.V0808TimeOriginalHistoryIndex.same_length
#assert_standard_axioms ColdStartV13.V0808TimeOriginalHistoryIndex.actual
