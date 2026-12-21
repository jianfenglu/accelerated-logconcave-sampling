import ColdStartV13.VisitStackWholeTreeRestriction

namespace ColdStartV13.VisitStackWholeTreeReadoutUniqueness
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.ComparisonPhysicalDraws
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- Every chronological tape comes from a literal full original input.
This is a deterministic range fact only, not an equality of measures. -/
theorem raw_surj (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) (g₁ g₂ : ℝ) :
    Function.Surjective (fun z : Input p (h+1) d=>rawTrace g₁ g₂ i z l) := by
  intro a
  let r := fullSlots i hi l hl
  let hr := rows_nodup i hi l hl
  let y := write r (0:S) a
  refine ⟨draw g₁ g₂ (pack p h d y),?_⟩
  exact (VisitStackWholeTreeNativeRestriction.pack_draw i hi l hl g₁ g₂ y).symm.trans
    (read_write r hr (0:S) a)

/-- Keep the e already selected with the full chronological momentum
Book, when transferring quantitative properties of the physical
program validated on the very same root and complete trace. -/
theorem same_chart {Y : Type*} (i : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length≤h) (g₁ g₂ : ℝ)
    (e f : Tape X l.length→Y)
    (hRaw : ∀ z : Input p (h+1) d,e (rawTrace g₁ g₂ i z l)=f (rawTrace g₁ g₂ i z l)) :
    e=f := by
  funext a
  obtain ⟨z,rfl⟩ := raw_surj (d:=d) i hi l hl g₁ g₂ a
  exact hRaw z

end
end ColdStartV13.VisitStackWholeTreeReadoutUniqueness
#print axioms ColdStartV13.VisitStackWholeTreeReadoutUniqueness.raw_surj
#print axioms ColdStartV13.VisitStackWholeTreeReadoutUniqueness.same_chart
