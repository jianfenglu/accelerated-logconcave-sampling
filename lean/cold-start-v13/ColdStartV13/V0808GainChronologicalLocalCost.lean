import ColdStartV13.VisitStackScaledReadRows
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace ColdStartV13.V0808GainChronologicalLocalCost
open MeasureTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open scoped BigOperators ENNReal
noncomputable section

/-- This scalar functional drops only the root. It counts each exact
native append once, in original chronological order. -/
def localCost {Y : Type*} [MeasurableSpace Y] {d : ℕ} : {n : ℕ}→(ReadIdx n→Y→Space d)→Measure Y→ℝ≥0∞
  | 0, _, _ => 0
  | n+1, K, Γ => localCost (d:=d) (n:=n) (fun a=>K (.inl a)) Γ+
      ∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K (.inr a) y‖^2) ∂Γ

end
end ColdStartV13.V0808GainChronologicalLocalCost
