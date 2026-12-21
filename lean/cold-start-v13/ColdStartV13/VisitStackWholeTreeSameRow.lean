import ColdStartV13.VisitStackWholeTreeRestriction
import ColdStartV13.VisitStackAuxiliaryBPNativeShear

namespace ColdStartV13.VisitStackWholeTreeSameRow
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)
local notation "B" => ColdStartV13.VisitTerminalAllNodeTape.B p h d
local notation "packed" => ColdStartV13.VisitTerminalFullArrayPack.pack

/-- The final shear leaves both actual tagged clock output ports
unchanged. Therefore the selected original preshear chart and that
block's own native ancestor chart share this row at every raw input. -/
theorem actual (F : Frame p q L X) (i k : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length+1≤h) (g₁ g₂ t : ℝ) (u : UBox)
    (E₀ : B≃B) (C : S≃S) (hC : C=native (E₀.trans (shearPack t)))
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hfit : ∀ z : Input p (h+1) d, (e (rawTrace g₁ g₂ i z (k::l))).2=
      actualLocalReadout F g₁ g₂ (rayAt i l (Nat.le_of_succ_le hl)) u z)
    (hRows : let w := atNode i hi l (by omega)
      ∀ y : S, (peek (slot (some (.inl w))) (C y),peek (slot (some (.inr w))) (C y)) =
        actualLocalReadout F g₁ g₂ w.val u (draw g₁ g₂ (packed p h d y))) :
    let w := atNode i hi l (by omega)
    let r := fullSlots i hi (k::l) hl
    let D := VisitNativeTraceReinsertion.chart (d:=d) r (rows_nodup i hi (k::l) hl) e
    (∀ y : S,readBlock (slot (some (.inl w))) (native E₀ y).2 =
      readBlock (slot (some (.inl w))) (D y).2) ∧
    (∀ y : S,readBlock (slot (some (.inr w))) (native E₀ y).2 =
      readBlock (slot (some (.inr w))) (D y).2) := by
  intro w r D
  have hS (y : S) : (C y).2=(native E₀ y).2 := by
    rw [hC]
    have hp := congrArg (fun z : S=>z.2) (congrFun (factor E₀ t) y)
    simpa only [Function.comp_apply, shearAmbient] using hp
  have hPair (y : S) :
      (peek (slot (some (.inl w))) (native E₀ y),peek (slot (some (.inr w))) (native E₀ y)) =
      (peek (slot (some (.inl w))) (D y),peek (slot (some (.inr w))) (D y)) := by
    change (readBlock (slot (some (.inl w))) (native E₀ y).2,
      readBlock (slot (some (.inr w))) (native E₀ y).2) = _
    rw [←hS y]
    have hPhysical := hRows y
    have hChrono := VisitStackWholeTreeNativeRestriction.endpoint_read F i k hi l hl g₁ g₂ u e hfit y
    exact hPhysical.trans hChrono.symm
  exact ⟨fun y=>congrArg (fun v : X×X=>v.1) (hPair y),
    fun y=>congrArg (fun v : X×X=>v.2) (hPair y)⟩

end
end ColdStartV13.VisitStackWholeTreeSameRow
#print axioms ColdStartV13.VisitStackWholeTreeSameRow.actual
