import ColdStartV13.VisitStackAuxiliaryActualLayers
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitCoefficientFreshPhysicalCenter

namespace ColdStartV13.VisitStackAuxiliaryCoefficientCenter
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (Total p (h+1)+1) d

def port (w : N p h) : Fin (ClockScheduledRetainedColumn.size p (h+1)) :=
  ⟨(pickSlot (h+1) (key w)).val-1,(pickSlot_exact (present w)).choose⟩

/-- These are the literal labels of every full-tree row in the coefficient
bank, including proper ancestors (not a count or a same-covariance claim). -/
theorem bank_ports (w : N p h) (y : A) :
    (reads p (h+1) d).W (key w) (VisitCoefficientSplitArray.keep y)=
      readBlock (noise (port w)).castSucc y ∧
    (reads p (h+1) d).G (key w) (VisitCoefficientSplitArray.keep y)=
      readBlock (active (port w)).castSucc y := by
  have hh : (pickSlot (h+1) (key w)).val-1 < ClockScheduledRetainedColumn.size p (h+1) :=
    (pickSlot_exact (present w)).choose
  constructor
  · change readLabel p (h+1) d true (key w) (VisitCoefficientSplitArray.keep y)=_
    unfold readLabel
    rw [dite_eq_left hh]
    exact VisitCoefficientFreshPhysicalCenter.keep_block (noise (port w)) y
  · change readLabel p (h+1) d false (key w) (VisitCoefficientSplitArray.keep y)=_
    unfold readLabel
    rw [dite_eq_left hh]
    exact VisitCoefficientFreshPhysicalCenter.keep_block (active (port w)) y

theorem root_port (y : A) :
    (reads p (h+1) d).Z (VisitCoefficientSplitArray.keep y)=readBlock 0 y := by
  change readBlock 0 (VisitCoefficientSplitArray.keep y)=_
  exact VisitCoefficientFreshPhysicalCenter.keep_block 0 y

/-- If the compact array preserves the tagged physical reads then the
entire recursive ancestral center is identical at each vertex. The
bridge is deterministic, including on points outside a full-measure set. -/
theorem center (F : Frame p q L X) (b : B p h d) (g₁ g₂ : ℝ) (y : A)
    (hz : b.1.2=readBlock 0 y)
    (hr : ∀w : N p h,b.2 w=(readBlock (noise (port w)).castSucc y,
                              readBlock (active (port w)).castSucc y))
    (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    let z := draw g₁ g₂ b
    rawCenter F g₁ g₂ i l z=
      VisitCoefficientFreshPhysicalCenter.center F b.1.1 i l y := by
  intro z
  have hZ : source g₁ g₂ z=b := realized g₁ g₂ b
  have hx : z.1.1=b.1.1 := rfl
  have hz' : comparisonZ g₁ g₂ z=(reads p (h+1) d).Z (VisitCoefficientSplitArray.keep y) := by
    exact (congrArg (fun a : B p h d=>a.1.2) hZ).trans (hz.trans (root_port y).symm)
  have hrow (w : N p h) :
      (actualW w.val z,actualG g₁ g₂ w.val z)=
      ((reads p (h+1) d).W (key w) (VisitCoefficientSplitArray.keep y),
       (reads p (h+1) d).G (key w) (VisitCoefficientSplitArray.keep y)) :=
    (congrArg (fun a : B p h d=>a.2 w) hZ).trans
      ((hr w).trans (Prod.ext (bank_ports w y).1.symm (bank_ports w y).2.symm))
  change F.physicalCenter z.1.1 (comparisonZ g₁ g₂ z) (fun a=>comparisonW a z)
      (fun a=>comparisonG g₁ g₂ a z) i l=
    F.physicalCenter b.1.1 ((reads p (h+1) d).Z (VisitCoefficientSplitArray.keep y))
      (fun a=>(reads p (h+1) d).W a (VisitCoefficientSplitArray.keep y))
      (fun a=>(reads p (h+1) d).G a (VisitCoefficientSplitArray.keep y)) i l
  rw [hx,hz']
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    have hp : rayPath (atNode i hi l hl').val=l := rayPath_rayAt i l hl'.le
    have hCur := hrow (atNode i hi l hl')
    change (comparisonW (nodePath i (rayPath (atNode i hi l hl').val)) z,
      comparisonG g₁ g₂ (nodePath i (rayPath (atNode i hi l hl').val)) z)=_ at hCur
    simp only [key,hp] at hCur
    have hW : comparisonW (nodePath i l) z=
        (reads p (h+1) d).W (nodePath i l) (VisitCoefficientSplitArray.keep y) := congrArg Prod.fst hCur
    have hG : comparisonG g₁ g₂ (nodePath i l) z=
        (reads p (h+1) d).G (nodePath i l) (VisitCoefficientSplitArray.keep y) := congrArg Prod.snd hCur
    simp only [Frame.physicalCenter]
    rw [ih hl'.le,hW,hG]

end
end ColdStartV13.VisitStackAuxiliaryCoefficientCenter
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientCenter.bank_ports
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientCenter.root_port
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientCenter.center
