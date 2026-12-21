import ColdStartV13.VisitMeanForceScoreBudget
import ColdStartV13.VisitMeanForceTableSliceBudget

/-! The explicit positive original raw gain action tariff, without
anticipating positivity/Fubini or asking for a measurable optimal plan.
This is shared verbatim by the pointwise and averaged continuations. -/
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => ℝ×(X×ℝ)

namespace ColdStartV13.VisitMeanForceCostObservable
def clip (s : ℝ) : ℝ := max 0 (min s (1/16))
theorem clip_mem (s : ℝ) : clip s ∈ Icc (0:ℝ) (1/16) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
theorem clip_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/16)) : clip s=s := by
  simp only [clip,min_eq_left hs.2,max_eq_right hs.1]
theorem clip_meas : Measurable clip := measurable_const.max (measurable_id.min measurable_const)

end ColdStartV13.VisitMeanForceCostObservable

namespace ColdStartV13.VisitMeanForceSurvivalBudget
open ColdStartV13.VisitMeanForceCostObservable (clip)
def phase (C : Data d) (Λ : Measure (X×X)) : Measure (X×ℝ) :=
  Λ.fst.prod (bracketMeasure C.L)

def scoreAt (C : Data d) (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (q : A) : ℝ≥0∞ :=
  VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel q.2.1) (clip q.1) (max 10 q.2.2)

def tableAt (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (q : A) : ℝ≥0∞ :=
  VisitMeanForceTableSliceBudget.cost C 0 u ζ (Λ.condKernel q.2.1) q.2.1 (clip q.1) (max 10 q.2.2)

end ColdStartV13.VisitMeanForceSurvivalBudget

namespace ColdStartV13.VisitMeanForcePaidGainEnvelope
open ColdStartV13.VisitMeanForceSurvivalBudget (scoreAt tableAt)
def price (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (ξ : ℝ) (q : A) : ℝ≥0∞ :=
  ENNReal.ofReal (4*ξ^2)*scoreAt C ζ Λ q+
    ENNReal.ofReal ((2:ℝ)^86*(C.q⁻¹)^24*C.a)*tableAt C u ζ Λ q

end ColdStartV13.VisitMeanForcePaidGainEnvelope
end
