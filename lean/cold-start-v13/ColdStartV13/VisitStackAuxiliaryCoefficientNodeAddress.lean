import ColdStartV13.VisitStackAuxiliaryCoefficientCenter
import ColdStartV13.VisitCoefficientRetainedRows

namespace ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientChartAddresses ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitStackAuxiliaryCoefficientCenter
open ColdStartV13.VisitLocalActualRayEnvelope
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def root (C : Data d) (w : N C.p h) : Root C.p :=
  ⟨w.val.2.1,w.property.2⟩

def branch (C : Data d) (H : C.H=h+1) (w : N C.p h) : Prefix C.p C.H :=
  ⟨⟨w.val.1.val,by rw [H,Nat.add_sub_cancel];exact w.property.1⟩,w.val.2.2⟩

theorem label (C : Data d) (H : C.H=h+1) (w : N C.p h) :
    nodePath (root C w).val (List.ofFn (branch C H w).2)=key w := rfl

/-- Coefficient row and native tree labels read the exact same W/G,
including in dimension zero; no equality of opaque chosen indices or
uniqueness of a proof of a list lookup is required. -/
theorem wide_ports (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let j := nodeSlot C (root C w) (branch C H w)
    (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)=
        (readBlock (noise (port w)).castSucc y',readBlock (active (port w)).castSucc y') := by
  intro hA y' j
  have hs := (synchronized (d:=d) (root C w) (branch C H w)).choose_spec.2
  change (reads C.p C.H d).W (key w)=readBlock (noise j) ∧
    (reads C.p C.H d).G (key w)=readBlock (active j) at hs
  have e (side : Bool) :
      readLabel C.p C.H d side (key w) (VisitCoefficientSplitArray.keep y)=
      readLabel C.p (h+1) d side (key w) (VisitCoefficientSplitArray.keep y') := by
    have gen (H₀ : ℕ) (e : H₀=h+1) (z : ArraySpace (Total C.p H₀+1) d) :
        readLabel C.p H₀ d side (key w) (VisitCoefficientSplitArray.keep z)=
        readLabel C.p (h+1) d side (key w)
          (VisitCoefficientSplitArray.keep ((congrArg (fun j=>Total C.p j+1) e) ▸ z)) := by
      subst H₀
      rfl
    exact gen C.H H y
  refine Prod.ext ?_ ?_
  · rw [←VisitCoefficientFreshPhysicalCenter.keep_block (noise j),←hs.1]
    exact (e true).trans (bank_ports w y').1
  · rw [←VisitCoefficientFreshPhysicalCenter.keep_block (active j),←hs.2]
    exact (e false).trans (bank_ports w y').2
end
end ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress.label
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress.wide_ports
