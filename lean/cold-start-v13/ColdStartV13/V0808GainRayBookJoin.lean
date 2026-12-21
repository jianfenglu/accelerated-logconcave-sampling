import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRayRowBookWitness
import ColdStartV13.V0808GainNativeSpareShift

/-! Chart is the exact original selected chronological compact parallel lift; this exports the literal Slots witness expected by the verified NativeProjection theorem. -/
namespace ColdStartV13.V0808GainRayBookJoin
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout actualW actualG rayPath)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size not_spare)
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
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem actual (D : Data d) (height : D.H=h+1) (i : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length<h) (u : UBox) :
    let S := State d (M D.p h)
    let w := atNode i hi l hl
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let hs := rows_nodup i hi (i::l) hh
    let sp := Fin.last (physicalCount D.p h+size D.p h)
    ∃ (e : Tape X (l.length+1)≃Tape X (l.length+1)),
      let C := VisitNativeTraceReinsertion.chart s hs e
      V0808GainRayRowBookWitness.LocalTape (h:=h) D i l u e ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ sp∉s.rows ∧
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧ (∀y : S,(C y).1=y.1) ∧
      (∀y : S,peek sp (C y)=peek sp y) ∧
      (∀(y : S) (a : X),C (y+atom sp a)=C y+atom sp a) ∧
      (∀ (g₁ g₂ : ℝ) (y : S), let z := draw g₁ g₂ (pack D.p h d y)
        s.pack (C y)=(obsTrace D.frame D.p1 g₁ g₂ i z l hl.le,actualLocalReadout D.frame g₁ g₂ w.val u z)) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (x z : X)
        (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ), (∑k,(b k)^2≤4) →
        ENNReal.ofReal (‖displacement C b (take height (x,y)) z‖^2)≤
          ENNReal.ofReal (D.q⁻¹^100*D.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z)) := by
  intro S w hh s hs sp
  obtain ⟨e,hBook,hD,hI,hPosition,hTape,hW⟩ :=
    V0808GainRayRowBookWitness.actual D height i i hi l hh u
  let E := VisitNativeTraceReinsertion.chart s hs e
  have hOff : sp∉s.rows := by
    intro h
    change sp∈(fullSlots i hi (i::l) hh).rows at h
    rw [V0808GainPhysicalSlots.rows_eq] at h
    obtain ⟨j,_,hj⟩ := List.mem_map.mp h
    exact not_spare j hj
  have hHere := VisitTraceExtension.parallelChart_jets s.pack s.fill (pack_fill s hs) e hD hI
  obtain ⟨hSp,hTrans⟩ := V0808GainNativeSpareShift.chart_spare s hs e sp hOff
  have hFit (y : S) : s.pack (E y)=e (s.pack y) := read_write s hs y _
  let π : Tape X (l.length+1)→X := fun a=>(splitCLM (l.length+1) a).1
  have hFirst (y : S) : π (s.pack y)=y.1 := by
    let A := VisitStackProgramRoutes.unpack (s.pack y)
    have h : s.pack y=VisitStackProgramRoutes.pack y.1 A := packs_position s y
    exact (congrArg π h).trans (congrArg Prod.fst (split_pack (l.length+1) y.1 A))
  have hX (y : S) : (E y).1=y.1 :=
    (hFirst (E y)).symm.trans ((congrArg π (hFit y)).trans
      ((show π (e (s.pack y))=π (s.pack y) from hPosition (s.pack y)).trans (hFirst y)))
  refine ⟨e,hBook,hD,hI,hOff,hHere.1,hHere.2,hX,hSp,hTrans,?_,?_⟩
  · intro g₁ g₂ y z
    have hp := V0808GainPhysicalTaggedRead.pack_draw i hi (i::l) hh g₁ g₂ y
    have hChron : rawTrace g₁ g₂ i z (i::l)=
        (rawTrace g₁ g₂ i z l,actualW w.val z,actualG g₁ g₂ w.val z) := by
      have hpath : rayPath w.val=l := rayPath_rayAt i l hl.le
      change (rawTrace g₁ g₂ i z l,_,_)=_
      rw [actualW,actualG,hpath]
      rfl
    exact (hFit y).trans ((congrArg e (hp.trans hChron)).trans (hTape g₁ g₂ z))
  · intro t ht choice x z y b hb
    let n := l.length+1
    have hN : n≤D.k := (Nat.succ_le_of_lt hl).trans (by
      have hH : D.H≤D.k := Nat.div_le_self _ _
      omega)
    have hk := V0808GainPhysicalWCoeff.k_le_qInv D
    have hq : (2:ℝ)≤D.q⁻¹ :=
      (show (2:ℝ)≤D.k by exact_mod_cast (show 2≤D.k by have := D.k16;omega)).trans hk
    have hn : (n:ℝ)≤D.q⁻¹ := (show (n:ℝ)≤D.k by exact_mod_cast hN).trans hk
    have hc := V0808GainPhysicalWCoeff.actual (m:=1) hq D.pars.1.le
      (by norm_num only [Nat.cast_one]; linarith only [hq]) hn
    have hcoef : 4*V0808GainPhysicalWCoeff.firstC D.q D.a n*((n:ℝ)+1)≤D.q⁻¹^100*D.a := by
      calc
        _ = 4*((n:ℝ)+1)*V0808GainPhysicalWCoeff.firstC D.q D.a n := by ring
        _ ≤ _ := by simpa only [Nat.cast_one,mul_one] using hc
    exact (hW ht choice x z y b hb).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) (by positivity))

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainRayBookJoin.actual
end
end ColdStartV13.V0808GainRayBookJoin
