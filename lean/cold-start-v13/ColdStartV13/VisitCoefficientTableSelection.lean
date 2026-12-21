import ColdStartV13.VisitCoefficientWeightedTable
namespace ColdStartV13.VisitCoefficientTableSelection
open MeasureTheory ProbabilityTheory Set Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitTerminalNativeFubini ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.OuterTableColumns
open ColdStartV13.VisitPrecisionAverage ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitGrid
open scoped ENNReal
noncomputable section
variable {T J : Type*} [MeasurableSpace T] [Fintype J] {d : ℕ}
local notation "X" => Space d

theorem row_le {J : Type} [Fintype J] (t : ℝ) (F : Option J→ℝ≥0∞) (i : J) :
    F (some i)≤weighted t F :=
  (Finset.single_le_sum (s:=univ) (f:=fun i=>F (some i)) (fun _ _=>bot_le) (mem_univ i)).trans
    (self_le_add_right _ _)

theorem family_le {I J : Type} [Fintype I] [Fintype J] (t : ℝ) (F : Option J→ℝ≥0∞) (f : I→J) (hf : Function.Injective f) :
    (∑ k,F (some (f k)))≤weighted t F := by
  classical
  let emb : I↪J := ⟨f,hf⟩
  calc
    _ = ∑ j∈univ.map emb,F (some j) := (Finset.sum_map univ emb (fun j=>F (some j))).symm
    _ ≤ ∑ j,F (some j) := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>bot_le)
    _ ≤ _ := self_le_add_right _ _

theorem grid_le (C : Data d) (t : ℝ) (F : C.Idx→ℝ≥0∞) (i : Root C.p) (a : Prefix C.p C.H) :
    (∑ k,F (grid C i a k))≤weighted t F := by
  let f : Cube C.p→Discrete C.p C.H := fun k=>some (i,some (a,some (some k)))
  apply family_le t F f
  intro k l h;simpa [f] using h

theorem root_le (C : Data d) (t : ℝ) (F : C.Idx→ℝ≥0∞) :
    (∑ k : Root C.p,F (root C k))≤weighted t F := by
  let f : Root C.p→Discrete C.p C.H := fun k=>some (k,none)
  apply family_le t F f
  intro k l h;simpa [f] using h

theorem local_four (C : Data d) (t : ℝ) (F : C.Idx→ℝ≥0∞) (i : Root C.p) (a : Prefix C.p C.H) :
    (∑ k,F (grid C i a k))+4*F (prefixAddr C i a)≤5*weighted t F := by
  have h := add_le_add (grid_le C t F i a) (mul_le_mul_right
    (row_le t F (some (i,some (a,none)) : Discrete C.p C.H)) 4)
  exact h.trans_eq (by ring)

theorem initial_augmented (C : Data d) (t : ℝ) (F : C.Idx→ℝ≥0∞) :
    (∑ k : Root C.p,F (root C k))+F (some none)+ENNReal.ofReal (t^2)*F none≤3*weighted t F := by
  have h := add_le_add (add_le_add (root_le C t F) (row_le t F (none : Discrete C.p C.H)))
    (show ENNReal.ofReal (t^2)*F none≤weighted t F from self_le_add_left _ _)
  exact h.trans_eq (by ring)
end
end ColdStartV13.VisitCoefficientTableSelection
#print axioms ColdStartV13.VisitCoefficientTableSelection.local_four
#print axioms ColdStartV13.VisitCoefficientTableSelection.initial_augmented
