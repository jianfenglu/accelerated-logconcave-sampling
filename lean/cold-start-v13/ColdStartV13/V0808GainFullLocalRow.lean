import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRayRowWitness
import ColdStartV13.VisitTerminalAllVisitChart

/-! The whole native B ≃ B selector is the literal parallel lift of its
actual path on the compact bank. No alternative whole-tree reconstruction
or extra assumption about a preselected gate is used. -/
namespace ColdStartV13.V0808GainFullLocalRow
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout actualW actualG rayPath)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitNativeChronologicalBridge (packs_position)
open ColdStartV13.VisitStackTapeIso (splitCLM split_pack)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (pack native)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryFullLabels (slot)
open ColdStartV13.V0808GainPhysicalWCoeff (firstC)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem actual (D : Data d) (H : D.H=h+1) (i : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length<h) :
    let S := State d (M D.p h)
    let w := atNode i hi l hl
    let n := l.length+1
    ∃ E : S≃S,Differentiable ℝ E ∧
      (∀ y : S,(peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
        actualLocalReadout D.frame 0 0 w.val zeroGain (draw 0 0 (pack D.p h d y))) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (u : D.ClockChoice) (x z : X)
          (y : ArraySpace (Total D.p D.H+1) d) (v : Fin (M D.p h)→ℝ), (∑j,(v j)^2≤4) →
          ENNReal.ofReal (‖displacement E v (take H (x,y)) z‖^2)≤
            ENNReal.ofReal (4*firstC D.q D.a n*((n:ℝ)+1))*
              weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x k y z)) := by
  intro S w n
  let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
  let s := fullSlots i hi (i::l) hh
  let hs := rows_nodup i hi (i::l) hh
  obtain ⟨e,hD,hI,_,hTape,hW⟩ := V0808GainRayRowWitness.actual D H i i hi l hh zeroGain
  let E := VisitNativeTraceReinsertion.chart s hs e
  have he := (VisitTraceExtension.parallelChart_jets (s.pack (d:=d)) s.fill (pack_fill s hs) e hD hI).1
  refine ⟨E,he.differentiable (by norm_num),?_,hW⟩
  intro y
  let z := draw 0 0 (pack D.p h d y)
  have hChron : rawTrace 0 0 i z (i::l)=
      (rawTrace 0 0 i z l,actualW w.val z,actualG 0 0 w.val z) := by
    have hpath : rayPath w.val=l := rayPath_rayAt i l hl.le
    change (rawTrace 0 0 i z l,_,_)=_
    rw [actualW,actualG,hpath];rfl
  have hp := V0808GainPhysicalTaggedRead.pack_draw i hi (i::l) hh 0 0 y
  have hfit : s.pack (E y)=e (s.pack y) := read_write s hs y _
  have h := hfit.trans ((congrArg e (hp.trans hChron)).trans (hTape 0 0 z))
  exact congrArg (fun a : Tape X (l.length+1)=>a.2) h

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainFullLocalRow.actual
end
end ColdStartV13.V0808GainFullLocalRow
