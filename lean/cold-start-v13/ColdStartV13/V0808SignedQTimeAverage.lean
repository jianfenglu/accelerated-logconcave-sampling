import ColdStartV13.V0106PreparedAggregate
import ColdStartV13.V0903QuantitativeScalarLength
import ColdStartV13.V0808FejerBracketSwap

/-! Exact scalar transport of the currently proved native signed root read.
The inputs here are the actual fixed-clock read and the same rate used by
`VisitActualGainTimeAbsorb`, not a new numerical estimate or a new law. -/
namespace ColdStartV13.V0808SignedQTimeAverage
open Set Filter MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open V0106PrefixReceiver (Hist n theta)
open OuterTableColumns (bracketMeasure)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open KineticLengthHistoryLaw (lengthScalarLaw)
open VisitLengthDensity (law)
open VisitController (gridN)
open VisitPathComparisonScalar (timeAvg massMismatch)
noncomputable section
variable {d : ℕ}
local notation "τ" => V0808BracketWeakFTC.time (1/2)
local notation "br" => bracketMeasure
local notation "wt" => V0808FejerBracketSwap.weight

theorem readback (C : Data d) (hist : Hist) (j : ℕ)
    (D : ℝ → ℝ × ℝ → ℝ) (K E : ℝ → ℝ → ℝ)
    (hWatch : ∀ᵐ s ∂law d j, Integrable (D s) (Measure.prod τ (br C.L)))
    (hRead : let Λ := phaseLaw C.frame (n C) (theta C) hist j
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
      ∀ᵐ s ∂law d j, ∀ᵐ w ∂br C.L,
        VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ (s,w) =
          s * (∫ t in (0:ℝ)..(1/2), wt C.p t * D s (t,w)))
    (hRate : ∀ᵐ s ∂law d j, ∀ᵐ t ∂τ,
      V0808BracketWeakFTC.rate (br C.L) (D s) t = s * K t s + E t s) :
    V0106PreparedAggregate.root C hist j =
      timeAvg (law d j) (1/2) (fun t s => s * massMismatch
        (VisitActualFejerDiscrepancy.ν (gridN C.p)) t * (s * K t s + E t s)) := by
  let Λ := phaseLaw C.frame (n C) (theta C) hist j
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
  let π := br C.L
  let : SFinite π := by unfold π bracketMeasure; infer_instance
  change (∫ s, ∫ w, VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ (s,w) ∂π ∂lengthScalarLaw) = _
  rw [← V0903QuantitativeScalarLength.actual d j]
  unfold timeAvg
  have hRead' : ∀ᵐ s ∂law d j, ∀ᵐ w ∂π,
      VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ (s,w) =
        s * (∫ t in (0:ℝ)..(1/2), wt C.p t * D s (t,w)) := hRead
  apply integral_congr_ae
  filter_upwards [hWatch,hRead',hRate] with s hs hq hr
  calc
    (∫ w, VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ (s,w) ∂π) =
        ∫ w, s * (∫ t in (0:ℝ)..(1/2), wt C.p t * D s (t,w)) ∂π :=
      integral_congr_ae hq
    _ = ∫ t in (0:ℝ)..(1/2), s * wt C.p t * V0808BracketWeakFTC.rate π (D s) t :=
      V0808FejerBracketSwap.fixed C.p π s (D s) hs
    _ = _ := by
      simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
      apply integral_congr_ae
      filter_upwards [hr] with t ht
      exact congrArg (fun z : ℝ => s * wt C.p t * z) ht

end
end ColdStartV13.V0808SignedQTimeAverage
#assert_standard_axioms ColdStartV13.V0808SignedQTimeAverage.readback
#print axioms ColdStartV13.V0808SignedQTimeAverage.readback
