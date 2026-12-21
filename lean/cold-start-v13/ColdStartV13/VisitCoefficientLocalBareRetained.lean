import ColdStartV13.VisitCoefficientLocalBareBill
import ColdStartV13.VisitTerminalCorrectedRow
namespace ColdStartV13.VisitCoefficientLocalBareRetained
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitCoefficientLocalBarePoint
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Actual bare marks are retained functions, not merely unchanged in
one isolated one-dimensional calculation. The same genuine rows and
chronological center survive deletion and reinsertion of the spare. -/
theorem bare_reinsert (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (terminal : Bool) (kind : Field) (x : X) (k : Option Bool×Fin d)
    (y : ArraySpace (Total C.p C.H+1) d) :
    nativeBare C u i a terminal kind x k (ins (keep y))=nativeBare C u i a terminal kind x k y := by
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let j := nodeSlot C i a
  have h := ColdStartV13.VisitTerminalCorrectedRow.local_chart C r x i.val l j y
  have hc : center C.frame x i.val l (ins (keep y))=center C.frame x i.val l y := by
    simp only [VisitCoefficientFreshPhysicalCenter.center,ColdStartV13.VisitTerminalResidual.keep_ins]
  change bareField C u i a terminal kind (center C.frame x i.val l (ins (keep y)))
      (marksCLM d (chart C.frame r x i.val l j (ins (keep y)))) k =
    bareField C u i a terminal kind (center C.frame x i.val l y)
      (marksCLM d (chart C.frame r x i.val l j y)) k
  rw [h,hc]

def retainedBare (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (terminal : Bool) (kind : Field) (x : X) (k : Option Bool×Fin d)
    (y : ArraySpace (Total C.p C.H) d) : ℝ :=
  nativeBare C u i a terminal kind x k (ins y)

theorem exact_and_smooth (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (terminal : Bool) (kind : Field) (x : X) (k : Option Bool×Fin d)
    (h : ContDiff ℝ 1 (nativeBare C u i a terminal kind x k)) :
    ContDiff ℝ 1 (retainedBare C u i a terminal kind x k) ∧
      (fun y=>retainedBare C u i a terminal kind x k (keep y))=
      nativeBare C u i a terminal kind x k :=
  ⟨h.comp ins.contDiff,funext (bare_reinsert C u i a terminal kind x k)⟩

#print axioms bare_reinsert
#print axioms exact_and_smooth
end
end ColdStartV13.VisitCoefficientLocalBareRetained
