import ColdStartV13.VisitCoefficientNativeChartData
import ColdStartV13.VisitCoefficientSourceAddresses
import ColdStartV13.VisitLocalAugmentedClockRows
/-! A single physical index selects both active Gaussian slots at the true
manuscript address. All Hessians at the Bochner chart are exactly the already
priced retained reads, including the predecessor radius. -/
namespace ColdStartV13.VisitCoefficientChartAddresses
open Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitProjectionSupport ColdStartV13.VisitProjectionWeights ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitLocalAugmentedClockRows
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d

theorem physical (i : Root p) (l : List (Clock p)) : PhysicalPath p l.length (nodePath i.val l) := by
  induction l with
  | nil => exact PhysicalPath.root _ i.property
  | cons h t ih => exact PhysicalPath.output ih h

theorem synchronized (i : Root p) (a : Prefix p H) :
    let addr := nodePath i.val (List.ofFn a.2)
    ∃ j : Fin (size p H), ((physicalWeights p H).get j).1=addr ∧
      (reads p H d).W addr=readBlock (noise j) ∧ (reads p H d).G addr=readBlock (active j) := by
  intro addr
  have h := (physical i (List.ofFn a.2)).has_weight H (by simpa only [List.length_ofFn] using a.1.isLt)
  obtain ⟨hi,he⟩ := pickSlot_exact h
  let n := (pickSlot H addr).val-1
  have hn : n<size p H := hi
  refine ⟨⟨n,hn⟩,he,?_,?_⟩ <;> simp [reads,readLabel,hn,n,noise,active]

theorem native_grid (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (terminal : Bool) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let addr := nodePath i.val l
    ∃ j : Fin (size C.p C.H), ((physicalWeights C.p C.H).get j).1=addr ∧
      ∀ (x : X) (y : ArraySpace (Total C.p C.H+1) d),
      let T := chart C.frame r x i.val l j y
      let R := physicalClockRadius C.p C.q C.L r
      let Y := physicalClockRows terminal C.frame hr.1 hr.2 0 (u i a) T
      r • projectBlock none T=pathRead x (C.w t u (prefixAddr C i a)).d (C.obs t u (prefixAddr C i a) x) (keep y) ∧
      ∀ k, R (.inl k)=pathRadius (C.w t u (grid C i a k)).d ∧
        Y (.inl k)=pathRead x (C.w t u (grid C i a k)).d (C.obs t u (grid C i a k) x) (keep y) := by
  intro l r hr addr
  obtain ⟨j,hj,hw,hg⟩ := synchronized (d:=d) i a
  refine ⟨j,hj,?_⟩
  intro x y T R Y
  obtain ⟨hX,hW,hG⟩ := VisitCoefficientNativeChartData.state C.frame r x i.val l j y
  have hc : r • projectBlock none T=center C.frame x i.val l y := by
    rw [hX,smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
  refine ⟨hc.trans (prefix_at C t u i a x (keep y)).2.symm,?_⟩
  intro k
  refine ⟨(grid_at C t u i a k x (keep y)).1.symm,?_⟩
  rw [(grid_at C t u i a k x (keep y)).2]
  change C.frame.localSolve r hr.1 hr.2 (0+r • projectBlock none T) (projectBlock (some false) T)
      (projectBlock (some true) T) k=C.frame.localSolve r hr.1 hr.2 _ _ _ k
  rw [zero_add,hc,hW,hG]
  change C.frame.localSolve r hr.1 hr.2 _ _ _ k=C.frame.localSolve r hr.1 hr.2 _
    ((reads C.p C.H d).W (nodePath i.val (List.ofFn a.2)) (keep y)) ((reads C.p C.H d).G (nodePath i.val (List.ofFn a.2)) (keep y)) k
  rw [hw,hg]
  rfl
end
end ColdStartV13.VisitCoefficientChartAddresses
#print axioms ColdStartV13.VisitCoefficientChartAddresses.native_grid
