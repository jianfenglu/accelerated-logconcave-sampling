import ColdStartV13.VisitGainTimeInitialGramTable
import ColdStartV13.VisitGainTimeInitialGramCoarse
import ColdStartV13.VisitMeanForceTableSliceBudget

/-! Embed each genuine active root address into the original
all-discrete table without changing its μ, p, ζ or sampled length. -/
namespace ColdStartV13.VisitGainTimeInitialGramDiscrete
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Discrete)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem inclusion (C : Data d) (f : Discrete C.p C.H→ℝ≥0∞) :
    (∑ i : Root C.p,f (some (i,none)))≤∑ j,f j := by
  classical
  let e : Root C.p ↪ Discrete C.p C.H :=
    ⟨fun i=>some (i,none),fun _ _ h=>congrArg Prod.fst (Option.some.inj h)⟩
  change (∑ i,f (e i))≤∑j,f j
  calc
    _ = ∑ j ∈ (Finset.univ.map e), f j := (Finset.sum_map Finset.univ e f).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    VisitGainTimeInitialGramCoarse.cost C ζ μ x s p≤
      VisitMeanForceTableSliceBudget.cost C t u ζ μ x s p := by
  have h := VisitGainTimeInitialGramTable.actual C ht u μ x ζ hs hp
  let f := fun j : Discrete C.p C.H=>rowCost C t u μ x ζ s p (some j)
  have hi := inclusion C f
  have hEq := VisitCoefficientSliceBudget.family C ht u μ x ζ hs hp
    (some : Discrete C.p C.H→C.Idx)
  exact h.trans (hi.trans_eq hEq.symm)

#print axioms inclusion
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialGramDiscrete

