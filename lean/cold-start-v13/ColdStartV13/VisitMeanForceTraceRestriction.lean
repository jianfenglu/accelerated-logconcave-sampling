import ColdStartV13.VisitMeanForceAncestralRead
import ColdStartV13.VisitImpulseCompactClockReads

/-! The physical padded phase tape restricts linearly to the exact
ancestral raw trace. Its retained gain tangent has one in the root
slot, zero in every ancestral W slot, and the original reduced G
weight in the second slot. The spare is not read. -/
namespace ColdStartV13.VisitMeanForceTraceRestriction
open Set ContinuousLinearMap
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitMeanForceLeafDirection (momentumColumn)
noncomputable section
variable {p h d:ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

def noiseAt (i:Root p) (l:List (Clock p)) (hl:l.length<h):Fin (Total p (h+1)+1):=
  (noise (tag (atNode i.val i.property l hl))).castSucc

def activeAt (i:Root p) (l:List (Clock p)) (hl:l.length<h):Fin (Total p (h+1)+1):=
  (active (tag (atNode i.val i.property l hl))).castSucc

def traceLift (i:Root p):(l:List (Clock p))→l.length≤h→Y→L[ℝ]VisitStackProgramRoutes.Array X l.length
  | [],_=>readBlock 0
  | _::l,hl=>
    let hs:l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    (traceLift i l hs.le).prod ((readBlock (noiseAt i l hs)).prod (readBlock (activeAt i l hs)))

def traceCoeff (i:Root p) (e:Fin (Total p (h+1)+1)→ℝ):
    (l:List (Clock p))→l.length≤h→VisitStackProgramRoutes.Array ℝ l.length
  | [],_=>e 0
  | _::l,hl =>
    let hs:l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    (traceCoeff i e l hs.le,(e (noiseAt i l hs),e (activeAt i l hs)))

theorem lift_read (e:Fin (Total p (h+1)+1)→ℝ) (z:X) (j:Fin (Total p (h+1)+1)):
    readBlock j (lift e z)=e j • z:=by
  ext k
  rfl

theorem restricted_column (i:Root p) (e:Fin (Total p (h+1)+1)→ℝ) (z:X)
    (l:List (Clock p)) (hl:l.length≤h):
    traceLift i l hl (lift e z)=colArray (traceCoeff i e l hl) z:=by
  induction l with
  | nil => exact lift_read e z 0
  | cons j l ih =>
    have hs:l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change (traceLift i l hs.le (lift e z),
        (readBlock (noiseAt i l hs) (lift e z),readBlock (activeAt i l hs) (lift e z)))=
      (colArray (traceCoeff i e l hs.le) z,(e (noiseAt i l hs) • z,e (activeAt i l hs) • z))
    exact Prod.ext (ih hs.le) (Prod.ext (lift_read e z _) (lift_read e z _))

theorem momentum_direction (i:Root p) (ζ:Reduction p (h+1)) (s β:ℝ)
    (l:List (Clock p)) (hl:l.length≤h):
    let e:=tangent β (retained p (h+1) ζ s) (bare p (h+1) ζ)
    momentumColumn (traceCoeff i e l hl):=by
  intro e
  induction l with
  | nil =>
    change e (0:Fin (Total p (h+1)+1))=1
    change tangent β (retained p (h+1) ζ s) (bare p (h+1) ζ) (0:Fin (Total p (h+1))).castSucc=1
    simp only [tangent,Fin.lastCases_castSucc,bare,Fin.cases_zero]
  | cons j l ih =>
    have hs:l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    change momentumColumn (traceCoeff i e l hs.le) ∧ e (noiseAt i l hs)=0
    refine ⟨ih hs.le,?_⟩
    simp only [noiseAt,e,tangent,Fin.lastCases_castSucc,bare,noise,Fin.cases_succ,Fin.addCases_right]

theorem true_read (i:Root p) (l:List (Clock p)) (hl:l.length≤h)
    (g₁ g₂:ℝ) (x:X) (y:Y):
    traceLift i l hl y=unpack (rawTrace g₁ g₂ i.val (compactDraw g₁ g₂ x y) l):=by
  let V:=compactDraw g₁ g₂ x y
  induction l with
  | nil =>
    change readBlock 0 y=comparisonZ g₁ g₂ V
    exact (root_read g₁ g₂ x y).symm
  | cons j l ih =>
    have hs:l.length<h:=by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w:=atNode i.val i.property l hs
    have hpath:rayPath w.val=l:=rayPath_rayAt i.val l hs.le
    have hroot:w.val.2.1=i.val:=rfl
    have hp:=pair_read g₁ g₂ x y w
    have hW:readBlock (noiseAt i l hs) y=comparisonW (nodePath i.val l) V:=by
      change readBlock (noise (tag w)).castSucc y=
        comparisonW (nodePath i.val l) (compactDraw g₁ g₂ x y)
      simpa only [actualW,hroot,hpath] using hp.1.symm
    have hG:readBlock (activeAt i l hs) y=comparisonG g₁ g₂ (nodePath i.val l) V:=by
      change readBlock (active (tag w)).castSucc y=
        comparisonG g₁ g₂ (nodePath i.val l) (compactDraw g₁ g₂ x y)
      simpa only [actualG,hroot,hpath] using hp.2.symm
    change (traceLift i l hs.le y,(readBlock (noiseAt i l hs) y,readBlock (activeAt i l hs) y))=
      (unpack (rawTrace g₁ g₂ i.val V l),(comparisonW (nodePath i.val l) V,comparisonG g₁ g₂ (nodePath i.val l) V))
    exact Prod.ext (ih hs.le) (Prod.ext hW hG)

end
end ColdStartV13.VisitMeanForceTraceRestriction
#print axioms ColdStartV13.VisitMeanForceTraceRestriction.restricted_column
#print axioms ColdStartV13.VisitMeanForceTraceRestriction.momentum_direction
#print axioms ColdStartV13.VisitMeanForceTraceRestriction.true_read
