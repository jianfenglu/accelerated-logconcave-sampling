import ColdStartV13.VisitStackWholeTreeRestriction

namespace ColdStartV13.VisitStackWholeTreeChronoReadout
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- Recover the physical chronological tape equation from the actual
reinsertion identity, without adding a new endpoint witness. -/
theorem endpoint (F : Frame p q L X) (i k : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length+1≤h) (u : UBox)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (obs : ℝ→ℝ→Input p (h+1) d→Tape X l.length)
    (hwrite : let r := fullSlots i hi (k::l) hl
      let hr := rows_nodup i hi (k::l) hl
      let w := rayAt i l (Nat.le_of_succ_le hl)
      ∀ g₁ g₂ (z : Input p (h+1) d) (y : S),
        VisitNativeTraceReinsertion.chart r hr e (write r y (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)) =
          write r y (obs g₁ g₂ z,
            actualLocalReadout F g₁ g₂ w u z)) :
    ∀ g₁ g₂ (z : Input p (h+1) d),
      (e (rawTrace g₁ g₂ i z (k::l))).2=
        actualLocalReadout F g₁ g₂ (rayAt i l (Nat.le_of_succ_le hl)) u z := by
  intro g₁ g₂ z
  let r := fullSlots i hi (k::l) hl
  let hr := rows_nodup i hi (k::l) hl
  let w := rayAt i l (Nat.le_of_succ_le hl)
  let t : Tape X (l.length+1) := (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)
  let b := actualLocalReadout F g₁ g₂ w u z
  have hstep : VisitNativeTraceReinsertion.chart r hr e (write r (0:S) t) =
      write r (0:S) (obs g₁ g₂ z,b) := hwrite g₁ g₂ z (0:S)
  rw [chart_write] at hstep
  have hpack := congrArg (fun y : S=>r.pack y) hstep
  simp only [read_write r hr] at hpack
  have hTrace : rawTrace g₁ g₂ i z (k::l)=t := by
    have hpath : rayPath w=l := rayPath_rayAt _ _ _
    change (rawTrace g₁ g₂ i z l,comparisonW (nodePath i l) z,
      comparisonG g₁ g₂ (nodePath i l) z) =
      (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)
    rw [actualW,actualG,hpath]; rfl
  rw [hTrace]
  have hRight : r.pack (write r (0:S) (obs g₁ g₂ z,b))=(obs g₁ g₂ z,b) :=
    read_write r hr (0:S) (obs g₁ g₂ z,b)
  have hBoth : e t=(obs g₁ g₂ z,b) := hpack.trans hRight
  exact congrArg (fun t : Tape X (l.length+1)=>t.2) hBoth

end
end ColdStartV13.VisitStackWholeTreeChronoReadout
#print axioms ColdStartV13.VisitStackWholeTreeChronoReadout.endpoint
