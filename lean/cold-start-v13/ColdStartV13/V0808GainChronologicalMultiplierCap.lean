import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMultiplierContract
import ColdStartV13.V0808GainChronologicalAnalyticSide
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.V0808GainB2PreshearInverse
import ColdStartV13.V0808GainMultiplierContraction

/-! The literal non-root B₂ multiplier is contractive. Only physical
radius conjugation is used; no minimum inverse radius or full-tree
chart is substituted on a chronological branch. -/
namespace ColdStartV13.V0808GainChronologicalMultiplierCap
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid (Clock Cube outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeTraceReinsertion (chart chart_off)
open ColdStartV13.VisitStackNativeFibreChart (chart_equiv)
open ColdStartV13.VisitNativeChronologicalBridge (label rows_label)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup)
open ColdStartV13.V0808GainRayRowBookWitness (LocalTape)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralEnteringBook (EnteringMaterial)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitNativeAugmentedTest (intoN)
open ColdStartV13.V0808GainNativeHighCostSplit (fixedMultiplier)
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)

theorem ray (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hBook : LocalTape (h:=h) C i l u e) :
    Contract C (chart (fullSlots i hi (i::l) hl) (rows_nodup i hi (i::l) hl) e) := by
  let r := fullSlots i hi (i::l) hl
  let hr := rows_nodup i hi (i::l) hl
  let E := chart r hr e
  have hA : 90≤C.A := by have := C.hA; omega
  have hn : l.length+1≤C.k := by
    have hH : C.H≤C.k := Nat.div_le_self _ _
    omega
  obtain ⟨R₀,P,hReal,hFib,_,_,hW,hSmall,hMixed,hTag,hTape⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip
      C.x₀ C.hmode h i l (Nat.le_of_succ_le hl) u
  obtain ⟨f,hf,_,_,_⟩ := chart_equiv P hFib
  obtain ⟨_,he⟩ := hBook.1
  have hRead : V0808GainStockChartIdentity.Read C i l hl u f := fun g b z=>(hf _).trans (hTape g b z)
  have hEq : f=e := V0806RawTraceRealization.unique_chart i i hi l hl 0 0 _ f e (hRead 0 0) (he 0 0)
  subst f
  have hRegular := V0806ChronologicalRegularity.actual C R₀ P hReal r hr e hf
  have hE : Differentiable ℝ E := (hRegular 1).1.1.differentiable (by simp)
  have hRadMatch := V0808GainB2WholeTableCharge.tagged_radius (k:=i) hi hTag hl
  let sr : Fin (M C.p h)→ℝ := physicalRadius C.q
  let hs := fun (k : Fin (M C.p h))=>(bounds C.frame k).1.ne'
  intro a v hv
  let T : NNReal := ⟨264241152*C.q⁻¹^11*C.a,by
    have hq : 0<C.q := C.frame.q_pos
    have ha : 0<C.a := C.pars.1
    positivity⟩
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) sr hs)
  let g : S C→A C := fun y=>(E (L.symm y)).2-(L.symm y).2
  have hB := V0808GainB2PreshearInverse.MixedPrice.actual hA C.k16 rfl C.cut hn
    R₀ P hW hSmall hMixed
  have hRows (k : Fin (M C.p h)) : LipschitzWith T (fun y=>readBlock k (g y)) := by
    by_cases hk : k∈r.rows
    · obtain ⟨j,hj⟩ := rows_label r k hk
      rw [←hj]
      exact V0808GainB2PreshearInverse.PhysicalRow.stamped E r hr R₀ P e hf j
        (fun _=>rfl) sr hs hRadMatch hB
    · have hOff : (fun y=>readBlock k (g y))=fun _ : S C=>(0:X) := by
        funext y
        change readBlock k ((E (L.symm y)).2-(L.symm y).2)=0
        have heq : readBlock k (E (L.symm y)).2=readBlock k (L.symm y).2 :=
          (chart_off r hr e k hk (L.symm y)).1
        rw [map_sub,heq,sub_self]
      rw [hOff]
      exact (LipschitzWith.const (0:X)).weaken zero_le
  have hCard : (M C.p h:ℝ)≤C.q⁻¹ := by
    rw [show h=C.H-1 by omega]
    exact V0808GainFullCount.actual C
  have hBudget := V0808GainB2PreshearInverse.SmallBudget.actual hA C.k16 rfl C.cut hCard
  have hLip : (((((M C.p h):NNReal)+1)*T):ℝ)≤1/2 := by
    have hCoef : (((((M C.p h):NNReal)+1)*T):ℝ)=((M C.p h:ℝ)+1)*(264241152*C.q⁻¹^11*C.a) :=
      congrArg₂ (fun x z : ℝ=>(x+1)*z) (NNReal.coe_natCast (M C.p h)) rfl
    rw [hCoef]
    exact hBudget.2.trans (by norm_num)
  have hg (y : S C) : ‖fderiv ℝ g y‖≤1/2 :=
    (norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=y)
      (V0808GainB2WholePreshearActual.ScaledInverse.array_lip g hRows)).trans hLip
  have hUnit (k : Fin (M C.p h)) : |sr k|≤1 := by
    rw [abs_of_pos (bounds C.frame k).1]
    exact (bounds C.frame k).2
  exact V0808GainMultiplierContraction.actual E hE sr hs hUnit a v hv hg

theorem local_row (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (b : Option (Cube C.p)) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hm : LocalMaterial C H w u b E c) : Contract C E := by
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
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (hm : EnteringMaterial C H w E c) : Contract C E := by
  let i := root C w
  obtain ⟨k,l,_,hl,e,hE,hBook,_⟩ := hm
  rw [hE]
  exact ray C H i.val i.property l hl (boxNode (outIndex k)) e hBook

end
end ColdStartV13.V0808GainChronologicalMultiplierCap
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMultiplierCap.ray
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMultiplierCap.local_row
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMultiplierCap.entering_row
