import ColdStartV13.VisitStackWholeTreeRestriction

namespace ColdStartV13.VisitStackWholeTreeEnteringCenter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitStackScaledPath (Program chart center)
open ColdStartV13.ComparisonPhysicalDraws
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- Pin the entering-center function of the actual selected full tree
to the same physical ancestor program, for all raw ambient points.
The only tape realization used is the exact deterministic draw. -/
theorem actual (F : Frame p q L X) (hp : 1≤p)
    (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h)
    (g₁ g₂ : ℝ) (P : Program X l.length) (c : S→X)
    (hCenter : ∀ y : S,c y=centerRay F g₁ g₂ (rayAt i l hl) (draw g₁ g₂ (pack p h d y)))
    (hChart : ∀ z : Input p (h+1) d,chart P (rawTrace g₁ g₂ i z l)=obsTrace F hp g₁ g₂ i z l hl)
    (hRead : ∀ z : Input p (h+1) d,center P (obsTrace F hp g₁ g₂ i z l hl)=rawCenter F g₁ g₂ i l z) :
    ∀ y : S,c y=center P (chart P ((fullSlots i hi l hl).pack y)) := by
  intro y
  let z := draw g₁ g₂ (pack p h d y)
  have hTape : (fullSlots i hi l hl).pack y=rawTrace g₁ g₂ i z l :=
    VisitStackWholeTreeNativeRestriction.pack_draw i hi l hl g₁ g₂ y
  calc
    _=centerRay F g₁ g₂ (rayAt i l hl) z := hCenter y
    _=rawCenter F g₁ g₂ i l z := centerRay_eq_raw F g₁ g₂ i l hl z
    _=center P (obsTrace F hp g₁ g₂ i z l hl) := (hRead z).symm
    _=center P (chart P ((fullSlots i hi l hl).pack y)) :=
      congrArg (center P) ((congrArg (chart P) hTape).trans (hChart z)).symm

end
end ColdStartV13.VisitStackWholeTreeEnteringCenter
#print axioms ColdStartV13.VisitStackWholeTreeEnteringCenter.actual
