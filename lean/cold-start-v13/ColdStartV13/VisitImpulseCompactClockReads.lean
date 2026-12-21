import ColdStartV13.VisitImpulseTreeRestriction
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.VisitImpulsePhysicalTreeEntropyPlan
import ColdStartV13.VisitCoefficientFreshPhysicalCenter

namespace ColdStartV13.VisitImpulseCompactClockReads
open Set ContinuousLinearMap
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceSlots ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Node" => N p h

def compactState (x : X) (y : Y) : State d (M p h) :=
  (x,VisitSubarrayCoordinates.keep (select (p:=p) (h:=h)) y)
def compactDraw (g₁ g₂ : ℝ) (x : X) (y : Y) : Input p (h+1) d :=
  draw g₁ g₂ (pack p h d (compactState x y))

theorem root_read (g₁ g₂ : ℝ) (x : X) (y : Y) :
    comparisonZ g₁ g₂ (compactDraw g₁ g₂ x y)=readBlock 0 y := by
  have hh := congrArg (fun z : B p h d=>z.1.2) (realized g₁ g₂ (pack p h d (compactState x y)))
  change comparisonZ g₁ g₂ (compactDraw g₁ g₂ x y)=
    readBlock (slot (p:=p) (h:=h) none) (VisitSubarrayCoordinates.keep (select (p:=p) (h:=h)) y) at hh
  exact hh.trans (read_keep_root y)

theorem pair_read (g₁ g₂ : ℝ) (x : X) (y : Y) (w : Node) :
    actualW w.val (compactDraw g₁ g₂ x y)=readBlock (noise (tag w)).castSucc y ∧
      actualG g₁ g₂ w.val (compactDraw g₁ g₂ x y)=readBlock (active (tag w)).castSucc y := by
  have hh := congrArg (fun z : B p h d=>z.2 w) (realized g₁ g₂ (pack p h d (compactState x y)))
  have hW := congrArg Prod.fst hh
  have hG := congrArg Prod.snd hh
  change actualW w.val (compactDraw g₁ g₂ x y)=
    readBlock (slot (some (.inl w))) (VisitSubarrayCoordinates.keep (select (p:=p) (h:=h)) y) at hW
  change actualG g₁ g₂ w.val (compactDraw g₁ g₂ x y)=
    readBlock (slot (some (.inr w))) (VisitSubarrayCoordinates.keep (select (p:=p) (h:=h)) y) at hG
  exact ⟨hW.trans (read_keep_W w y),hG.trans (read_keep_G w y)⟩

theorem label_read (w : Node) (y : Y) :
    readLabel p (h+1) d true (key w) (VisitCoefficientSplitArray.keep y)=readBlock (noise (tag w)).castSucc y ∧
      readLabel p (h+1) d false (key w) (VisitCoefficientSplitArray.keep y)=readBlock (active (tag w)).castSucc y := by
  have htag : (pickSlot (h+1) (key w)).val-1<ClockScheduledRetainedColumn.size p (h+1) := (tag w).isLt
  constructor
  · unfold readLabel
    rw [dite_eq_left htag]
    exact keep_block (noise (tag w)) y
  · unfold readLabel
    rw [dite_eq_left htag]
    exact keep_block (active (tag w)) y

theorem address_key (i : Root p) (l : List (Clock p)) (hl : l.length<h) :
    key (atNode i.val i.property l hl)=nodePath i.val l := by
  change nodePath i.val (rayPath (rayAt i.val l hl.le))=nodePath i.val l
  rw [rayPath_rayAt]

/-- The padded coefficient center is the literal compact chart center:
all its own earlier native W/G reads coincide, without requiring any
observable to factor through an assumed chart renderer. -/
theorem physical_center (F : Frame p q L X) (g₁ g₂ : ℝ) (x : X) (y : Y) (i : Root p)
    (l : List (Clock p)) (hl : l.length≤h) :
    let V := compactDraw g₁ g₂ x y
    VisitCoefficientFreshPhysicalCenter.center F x i.val l y=
      F.physicalCenter x (comparisonZ g₁ g₂ V) (fun s=>comparisonW s V)
        (fun s=>comparisonG g₁ g₂ s V) i.val l := by
  intro V
  have hZ := root_read (p:=p) (h:=h) g₁ g₂ x y
  have hh : (reads p (h+1) d).Z (VisitCoefficientSplitArray.keep y)=comparisonZ g₁ g₂ V := by
    change readBlock (0 : Fin (Total p (h+1))) (VisitCoefficientSplitArray.keep y)=_
    exact (keep_block _ _).trans hZ.symm
  unfold VisitCoefficientFreshPhysicalCenter.center inputs
  change F.physicalCenter x ((reads p (h+1) d).Z (VisitCoefficientSplitArray.keep y))
    (fun s=>(reads p (h+1) d).W s (VisitCoefficientSplitArray.keep y))
    (fun s=>(reads p (h+1) d).G s (VisitCoefficientSplitArray.keep y)) i.val l=_
  rw [hh]
  induction l with
  | nil => rfl
  | cons j l ih =>
      have hlt : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      let w := atNode i.val i.property l hlt
      have hkey : key w=nodePath i.val l := address_key i l hlt
      have hW := (pair_read g₁ g₂ x y w).1.trans (label_read w y).1.symm
      have hG := (pair_read g₁ g₂ x y w).2.trans (label_read w y).2.symm
      change comparisonW (key w) V=(reads p (h+1) d).W (key w) (VisitCoefficientSplitArray.keep y) at hW
      change comparisonG g₁ g₂ (key w) V=(reads p (h+1) d).G (key w) (VisitCoefficientSplitArray.keep y) at hG
      rw [hkey] at hW hG
      simp only [Frame.physicalCenter,ih hlt.le,hW,hG]

theorem centre_read (F : Frame p q L X) (g₁ g₂ : ℝ) (x : X) (y : Y) (w : Node) :
    centerRay F g₁ g₂ w.val (compactDraw g₁ g₂ x y)=
      VisitCoefficientFreshPhysicalCenter.center F x w.val.2.1 (rayPath w.val) y := by
  let i : Root p := ⟨w.val.2.1,w.property.2⟩
  have hl : (rayPath w.val).length≤h := by
    simpa only [rayPath,List.length_ofFn] using w.property.1.le
  unfold centerRay
  change F.physicalCenter x (comparisonZ g₁ g₂ (compactDraw g₁ g₂ x y))
    (fun s=>comparisonW s (compactDraw g₁ g₂ x y)) (fun s=>comparisonG g₁ g₂ s (compactDraw g₁ g₂ x y))
    i.val (rayPath w.val) = _
  exact (physical_center F g₁ g₂ x y i (rayPath w.val) hl).symm

def zeroTime (t : Icc (0:ℝ) 1) : UBox :=
  (t,⟨0,by constructor <;> norm_num⟩,⟨1/2,by constructor <;> norm_num⟩)

theorem clock_literal (F : Frame p q L X) (g₁ g₂ : ℝ) (t : Icc (0:ℝ) 1)
    (w : Node) (z : Input p (h+1) d) :
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    actualLocalReadout F g₁ g₂ w.val (zeroTime t) z =
      phi0 F hr.1 hr.2 t (centerRay F g₁ g₂ w.val z,(actualW w.val z,actualG g₁ g₂ w.val z)) := by
  intro hr
  rw [phi0_eq,zeroRowG_eq p q L (radius q w.val.2.1 (rayPath w.val)) t]
  simp only [actualLocalReadout,localReadout,zeroTime,zeroRowW_eq,LocalZeroGainBlock.actualForce,actualLocalTableForce]

theorem chart (F : Frame p q L X) (g₁ g₂ : ℝ) (t : Icc (0:ℝ) 1) (x : X) (y : Y) (w : Node) :
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    actualLocalReadout F g₁ g₂ w.val (zeroTime t) (compactDraw g₁ g₂ x y)=
      phi0 F hr.1 hr.2 t
        (VisitCoefficientFreshPhysicalCenter.center F x w.val.2.1 (rayPath w.val) y,
         (readBlock (noise (tag w)).castSucc y,readBlock (active (tag w)).castSucc y)) := by
  intro hr
  rw [clock_literal,centre_read,(pair_read g₁ g₂ x y w).1,(pair_read g₁ g₂ x y w).2]

end
end ColdStartV13.VisitImpulseCompactClockReads
#print axioms ColdStartV13.VisitImpulseCompactClockReads.root_read
#print axioms ColdStartV13.VisitImpulseCompactClockReads.physical_center
#print axioms ColdStartV13.VisitImpulseCompactClockReads.chart

