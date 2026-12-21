import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806ChronologicalRegularity
import ColdStartV13.V0806FixedFourthRoutes
import ColdStartV13.V0808GainStockChartIdentity
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0808GainLiteralEnteringBook
import ColdStartV13.VisitStackOriginalTaggedEndpoint

/-! The literal chronological Book provides analytic side regularity
and the actual fourth-moment provider on one and the same chart.
Identification is done on the full raw tape before conditioning. -/
namespace ColdStartV13.V0808GainChronologicalAnalyticSide
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid (Clock Cube outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitStackNativeFibreChart (chart_equiv)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup)
open ColdStartV13.V0808GainRayRowBookWitness (LocalTape)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralEnteringBook (EnteringMaterial)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.V0806ChronologicalRegularity (Regular)
open ColdStartV13.V0806FixedFourth (ChartPrice)
open scoped ContDiff NNReal ENNReal
noncomputable section
variable {d h n : ℕ}
local notation "X" => Space d

private theorem priced_of_all (E : State d n→State d n) (hE : FiniteJet 2 E) :
    Priced E := by
  obtain ⟨M,hM,hB⟩ := hE.2
  let B : NNReal := ⟨M,zero_le_one.trans hM⟩
  have hL (x : State d n) : ‖fderiv ℝ E x‖₊≤B := by
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ E x‖≤M
    rw [←norm_iteratedFDeriv_one]
    exact hB 1 (by norm_num) (by norm_num) x
  have hDL (x : State d n) : ‖fderiv ℝ (fderiv ℝ E) x‖≤(B:ℝ) := by
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hB 2 (by norm_num) le_rfl x
  exact Priced.of_bound (hE.1.of_le (by simp))
    (lipschitzWith_of_nnnorm_fderiv_le (hE.1.differentiable (by simp)) hL) hDL

def Both (C : Data d) (E : State d (M C.p h)≃State d (M C.p h)) : Prop :=
  Regular E ∧ Priced E ∧ Priced E.symm ∧ ChartPrice C E

theorem ray (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hB : LocalTape (h:=h) C i l u e) :
    Both C (chart (fullSlots i hi (i::l) hl) (rows_nodup i hi (i::l) hl) e) := by
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨R,P,hReal,hFibre,_,_,_,_,_,_,hTape⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip
      C.x₀ C.hmode h i l (Nat.le_of_succ_le hl) u
  obtain ⟨a,ha,_,_,_⟩ := chart_equiv P hFibre
  obtain ⟨_,he⟩ := hB.1
  have hRead : V0808GainStockChartIdentity.Read C i l hl u a := fun g b z=> (ha _).trans (hTape g b z)
  have hEq : a=e := V0806RawTraceRealization.unique_chart i i hi l hl 0 0 _ a e
    (hRead 0 0) (he 0 0)
  subst a
  have hR := V0806ChronologicalRegularity.actual C R P hReal (fullSlots i hi (i::l) hl)
    (rows_nodup i hi (i::l) hl) e ha
  refine ⟨hR,priced_of_all _ (hR 2).1,priced_of_all _ (hR 2).2,?_⟩
  rw [V0808GainStockChartIdentity.chart_eq C i i hi l hl u e e he he]
  exact V0806FixedFourthRoutes.signed C H i i hi l hl u e he

theorem local_row (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (b : Option (Cube C.p)) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (hm : LocalMaterial C H w u b E c) : Both C E := by
  let i := root C w
  let l := List.ofFn (branch C H w).2
  have hl : l.length+1≤h := by
    change (List.ofFn (branch C H w).2).length+1≤h
    rw [List.length_ofFn]
    exact w.property.1
  obtain ⟨e,hE,hBook,_⟩ := hm
  rw [hE]
  exact ray C H i.val i.property l hl (box C H w u b) e hBook

theorem entering_row (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : EnteringMaterial C H w E c) : Both C E := by
  let i := root C w
  obtain ⟨k,l,_,hl,e,hE,hBook,_⟩ := hm
  rw [hE]
  exact ray C H i.val i.property l hl (boxNode (outIndex k)) e hBook

end
end ColdStartV13.V0808GainChronologicalAnalyticSide
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnalyticSide.ray
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnalyticSide.local_row
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnalyticSide.entering_row
