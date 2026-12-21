import ColdStartV13.VisitMeanForceOriginalPairColumn
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitNativeTraceSlots

namespace ColdStartV13.VisitMeanForceOriginalPairCenter
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitMeanForceOriginalPairLayout ColdStartV13.VisitMeanForceOriginalPairProjection
open ColdStartV13.VisitMeanForceOriginalPairColumn
noncomputable section
variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "N" => actualCount p H
local notation "Y" => ArraySpace (Total p H+1) d

theorem layout_root : (layout (p:=p) (H:=H)) (0 : Fin (Total p H)).castSucc=Sum.inl (rootSlot p H) :=
  root_layout p H

theorem layout_G (j : Fin (size p H)) :
    layout (active j).castSucc=Sum.inl (oldActive j) := active_layout j

theorem layout_W (j : Fin (size p H)) :
    layout (noise j).castSucc=Sum.inr (oldActive j) := by
  have h₀ : ¬(noise j).val<size p H+1 := by
    simp only [noise,Fin.val_succ,Fin.val_natAdd]
    omega
  have h₁ : (noise j).val<Total p H := (noise j).isLt
  change inLayout (noise j).castSucc=Sum.inr (oldActive j)
  unfold inLayout
  rw [dite_eq_right (show ¬(noise j).castSucc.val<size p H+1 from h₀),
    dite_eq_left (show (noise j).castSucc.val<Total p H from h₁)]
  apply congrArg Sum.inr
  apply Fin.ext
  simp only [noise,oldActive,Fin.val_castSucc,Fin.val_succ,Fin.val_natAdd]
  omega

/-- The full two-array physical center is literally the same on the
packed native tape, down to the entering center and every selected
ancestor's original G and W. Only named physical paths are read. -/
theorem actual {h : ℕ} (F : Frame p q L X) (i : Root p) (l : List (Clock p))
    (hl : l.length≤h) (x : X)
    (z : ArraySpace (actualCount p (h+1)) d × ArraySpace (actualCount p (h+1)) d) :
    center F x i.val l (packPair z)=F.physicalCenter x
      (readBlock (rootSlot p (h+1)) z.1)
      (fun a=>readBlock (pickSlot (h+1) a) z.2)
      (fun a=>readBlock (pickSlot (h+1) a) z.1) i.val l := by
  let y := packPair z
  have hRoot :
      (reads p (h+1) d).Z (keep y)=readBlock (rootSlot p (h+1)) z.1 := by
    change readBlock (0 : Fin (Total p (h+1))) (keep y)=_
    rw [keep_block]
    ext v
    exact gather_left layout z layout_root v
  unfold center inputs
  change F.physicalCenter x ((reads p (h+1) d).Z (keep y))
    (fun a=>(reads p (h+1) d).W a (keep y))
    (fun a=>(reads p (h+1) d).G a (keep y)) i.val l=_
  rw [hRoot]
  induction l with
  | nil => rfl
  | cons t a ih =>
    have hlt : a.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    have hPresent := physical_path_present i.val i.property a hlt
    let j : Fin (size p (h+1)) :=
      ⟨(pickSlot (h+1) (nodePath i.val a)).val-1,(pickSlot_exact hPresent).choose⟩
    have hp : 0<(pickSlot (h+1) (nodePath i.val a)).val := picked_val_pos (nodePath i.val a)
    have hj : oldActive j=pickSlot (h+1) (nodePath i.val a) := by
      apply Fin.ext
      change (pickSlot (h+1) (nodePath i.val a)).val-1+1=_
      omega
    have hW : (reads p (h+1) d).W (nodePath i.val a) (keep y)=
        readBlock (pickSlot (h+1) (nodePath i.val a)) z.2 := by
      change readLabel p (h+1) d true (nodePath i.val a) (keep y)=_
      unfold readLabel
      rw [dite_eq_left j.isLt]
      change readBlock (noise j) (keep y)=_
      rw [keep_block,←hj]
      ext v
      exact gather_right layout z (layout_W j) v
    have hG : (reads p (h+1) d).G (nodePath i.val a) (keep y)=
        readBlock (pickSlot (h+1) (nodePath i.val a)) z.1 := by
      change readLabel p (h+1) d false (nodePath i.val a) (keep y)=_
      unfold readLabel
      rw [dite_eq_left j.isLt]
      change readBlock (active j) (keep y)=_
      rw [keep_block,←hj]
      ext v
      exact gather_left layout z (layout_G j) v
    simp only [Frame.physicalCenter,ih hlt.le,hW,hG]

#print axioms actual
end
end ColdStartV13.VisitMeanForceOriginalPairCenter
