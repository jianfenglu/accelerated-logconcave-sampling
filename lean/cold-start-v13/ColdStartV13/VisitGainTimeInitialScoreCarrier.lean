import ColdStartV13.VisitGainTimeInitialWeightedScorePoint

/-! Fix the dependent time-address read independently of the outer
tape factorization. At a legal time the clamped address is identical. -/
namespace ColdStartV13.VisitGainTimeInitialScoreCarrier
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitInitialEntropyProductParams (Param β e)
open ColdStartV13.VisitGainTimeInitialWindowFields (render)
open ColdStartV13.VisitGainTimeInitialWindowCurvature (lengthSq)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_mem clipClock_eq)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitGainTimeInitialWeightedScorePoint (weightedPoint)
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
abbrev Time := Icc (0:ℝ) (1/2)

def address (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (v : Time) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r*(C.Z v.property u Λ ζ none r)

def clipped (t : ℝ) : Time := ⟨clipClock t,clipClock_mem t⟩

theorem clipped_eq {t : ℝ} (ht : t∈Time) : clipped t=⟨t,ht⟩ :=
  Subtype.ext (clipClock_eq ht)

def raw (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (t r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ p,let q : Param d := ((r,x),p)
    ∫⁻ y,lengthSq C (render C Λ ζ ((t,q),y))
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
    ∂bracketMeasure C.L ∂Λ.fst

theorem onSupport (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) {t r : ℝ}
    (ht : t∈Time) (hr : r∈Icc (0:ℝ) (1/16)) :
    raw C Λ ζ t r=address C u Λ ζ (clipped t) r := by
  have h : raw C Λ ζ t r=address C u Λ ζ ⟨t,ht⟩ r :=
    weightedPoint C ht u Λ ζ hr
  exact h.trans (congrArg (fun v : Time=>address C u Λ ζ v r) (clipped_eq ht).symm)

theorem onSample (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    (∫⁻ t in Time,∫⁻ r,raw C Λ ζ t r ∂law d step)=
      ∫⁻ t in Time,∫⁻ r,address C u Λ ζ (clipped t) r ∂law d step := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet Time)] with t ht
  apply lintegral_congr_ae
  filter_upwards [length_support d step] with r hr
  exact onSupport C u Λ ζ ht hr

#print axioms clipped_eq
#print axioms onSupport
#print axioms onSample
end
end ColdStartV13.VisitGainTimeInitialScoreCarrier
