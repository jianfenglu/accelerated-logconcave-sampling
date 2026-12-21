import ColdStartV13.VisitGainTimeInitialScoreCarrier

/-! The final tape-to-written-B_* glue only uses the positive observable
and its literal disintegration into the already proved score carrier. -/
namespace ColdStartV13.VisitGainTimeInitialTableScoreFinal
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitGainTimeInitialWindowFields (render render_meas)
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialWindowCurvature (score score_meas lengthSq)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitGainTimeInitialScoreCarrier (Time address clipped raw onSample)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def written (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) : ℝ≥0∞ :=
  ∫⁻ t in Time,∫⁻ r,address C u Λ ζ (clipped t) r ∂law d step

theorem observable (C : Data d) : Measurable (lengthSq C) := by
  have hlen : Measurable (fun y : VisitGainTimeInitialDirectBorel.TestParam d=>y.2.1.1) :=
    measurable_snd.fst.fst
  have hscore : Measurable (fun y : VisitGainTimeInitialDirectBorel.TestParam d=>‖score C y‖^2) :=
    (score_meas C).norm.pow_const 2
  exact (hlen.mul hscore).ennreal_ofReal

theorem window (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    (∫⁻ y,lengthSq C (render C Λ ζ y) ∂M)=written C step u Λ ζ := by
  let F : Tape C→ℝ≥0∞ := lengthSq C ∘ render C Λ ζ
  have hF : Measurable F := (observable C).comp (render_meas C Λ ζ)
  have h : (∫⁻ y,F y ∂M)=(∫⁻ t in Time,∫⁻ r,raw C Λ ζ t r ∂law d step) :=
    hM F hF
  exact h.trans (onSample C step u Λ ζ)

#print axioms observable
#print axioms window
end
end ColdStartV13.VisitGainTimeInitialTableScoreFinal
