import ColdStartV13.VisitEdropFrontierWeights
import ColdStartV13.VisitTerminalFullArrayPack

namespace ColdStartV13.VisitEdropSameBankForce
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitEdropFrontierWeights
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => Input p (h+1) d

theorem center_of_trace_eq (F : Frame p q L X) (g₁ g₂ : ℝ) (a b : A)
    (i : Clock p) (l : List (Clock p)) (he : rawTrace g₁ g₂ i a l=rawTrace g₁ g₂ i b l) :
    rawCenter F g₁ g₂ i l a=rawCenter F g₁ g₂ i l b := by
  induction l with
  | nil =>
    exact congrArg (fun z : X×X=>F.rootSolve z.1 z.2 i) he
  | cons j l ih =>
    have hx : rawTrace g₁ g₂ i a l=rawTrace g₁ g₂ i b l := congrArg Prod.fst he
    have hw : comparisonW (nodePath i l) a=comparisonW (nodePath i l) b :=
      congrArg (fun z=>z.2.1) he
    have hg : comparisonG g₁ g₂ (nodePath i l) a=comparisonG g₁ g₂ (nodePath i l) b :=
      congrArg (fun z=>z.2.2) he
    let r := radius q i l
    let hr := radius_bounds F.q_pos F.q_ceil i l
    change F.localSolve r hr.1 hr.2 (rawCenter F g₁ g₂ i l a)
      (comparisonW (nodePath i l) a) (comparisonG g₁ g₂ (nodePath i l) a) (outIndex j)=
      F.localSolve r hr.1 hr.2 (rawCenter F g₁ g₂ i l b)
        (comparisonW (nodePath i l) b) (comparisonG g₁ g₂ (nodePath i l) b) (outIndex j)
    rw [ih hx,hw,hg]

/-- A deterministic representation of the native bank may hold an
artificial spare or P; these are never compared. Its exact used bank
reads nevertheless determine the same actual comparison force field. -/
theorem actual (F : Frame p q L X) (g₁ g₂ : ℝ) (a b : A)
    (he : source g₁ g₂ a=source g₁ g₂ b) (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) :
    F.physicalForce a.1.1 (comparisonZ g₁ g₂ a) (fun j=>comparisonW j a)
      (fun j=>comparisonG g₁ g₂ j a) i l =
    F.physicalForce b.1.1 (comparisonZ g₁ g₂ b) (fun j=>comparisonW j b)
      (fun j=>comparisonG g₁ g₂ j b) i l := by
  have hTrace : rawTrace g₁ g₂ i a l=rawTrace g₁ g₂ i b l := by
    rw [←gather_source i hi l hl,←gather_source i hi l hl,he]
  exact congrArg (F.force (radius q i l)) (center_of_trace_eq F g₁ g₂ a b i l hTrace)

/-- The exact original finest read with this bank is the same finite
comparison force sum. No equality of the recovered full raw law. -/
theorem frontier_force (F : Frame p q L X) (g₁ g₂ : ℝ) (a b : A)
    (he : source g₁ g₂ a=source g₁ g₂ b) :
    readForce F h a.1.1 (comparisonZ g₁ g₂ a) (fun j=>comparisonW j a)
      (fun j=>comparisonG g₁ g₂ j a) =
    readForce F h b.1.1 (comparisonZ g₁ g₂ b) (fun j=>comparisonW j b)
      (fun j=>comparisonG g₁ g₂ j b) := by
  unfold readForce
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  obtain ⟨hi,hl,_⟩ := (frontier_spec h w.1.1 w.1.2 w.2).1 hw
  exact congrArg (fun y : X=>w.2 • y) (actual F g₁ g₂ a b he w.1.1 hi w.1.2 hl.le)

end
end ColdStartV13.VisitEdropSameBankForce
#print axioms ColdStartV13.VisitEdropSameBankForce.frontier_force
