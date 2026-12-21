import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainChronologicalMultiplierCap
import ColdStartV13.V0808GainChronologicalAnalyticSide
import ColdStartV13.V0808GainPhysicalRootFibre
import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackThirdCalculus

/-! Deterministic analytic and quantitative data on the already chosen
non-star book of the original gain table. No changed coefficient, chart,
or law enters this receiver. -/
namespace ColdStartV13.V0808GainChronologicalBookFrame
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid (Clock Cube outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N size slot not_spare Ix)
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.VisitNativeTraceReinsertion (chart chart_off)
open ColdStartV13.VisitNativeChronologicalBridge (label relativeRadius)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitStackThirdCalculus (PricedThird)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.V0806ChronologicalRegularity (Regular)
open ColdStartV13.V0806FixedFourth (ChartPrice)
open ColdStartV13.V0808GainChronologicalMultiplierCap (Contract)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds at_slot)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup rows_eq)
open ColdStartV13.V0808GainAllChartBook (Material height node)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.V0808GainLiteralEnteringBook (EnteringMaterial)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {d h n : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "spare" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)

/-- The original packed chart and its same-chart analytic/physical
certificates; the scalar column is not selected here. -/
def Frame (C : Data d) (E : S C≃S C) : Prop :=
  ∃ (n : ℕ) (book : Slots (M C.p h) n) (hbook : book.rows.Nodup)
    (e : Tape X n≃Tape X n),
    E=chart book hbook e ∧ spare C∉book.rows ∧ ContDiff ℝ 3 e ∧
      ContDiff ℝ 3 e.symm ∧ PricedThird E ∧ Priced E.symm ∧
      Regular E ∧ Contract C E ∧ ChartPrice C E

private theorem priced (E : State d n→State d n) (hE : FiniteJet 2 E) :
    Priced E := by
  obtain ⟨B,hB,hJet⟩ := hE.2
  let b : NNReal := ⟨B,zero_le_one.trans hB⟩
  have hL (x : State d n) : ‖fderiv ℝ E x‖₊≤b := by
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ E x‖≤B
    rw [←norm_iteratedFDeriv_one]
    exact hJet 1 (by norm_num) (by norm_num) x
  have hDL (x : State d n) : ‖fderiv ℝ (fderiv ℝ E) x‖≤(b:ℝ) := by
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hJet 2 (by norm_num) le_rfl x
  exact Priced.of_bound (hE.1.of_le (by simp))
    (lipschitzWith_of_nnnorm_fderiv_le (hE.1.differentiable (by simp)) hL) hDL

private theorem pricedThird {E : State d n≃State d n} (h : Regular E)
    (hE : Priced E) : PricedThird E := by
  have hReg := (h 3).1
  obtain ⟨B,hB,hJet⟩ := hReg.2
  exact ⟨hReg.1.of_le (by simp),hE,⟨⟨B,zero_le_one.trans hB⟩,
    fun y=>hJet 3 (by norm_num) le_rfl y⟩⟩

private theorem local_spare (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : (i::l).length≤h) :
    spare C∉(fullSlots i hi (i::l) hl).rows := by
  intro hm
  rw [rows_eq] at hm
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hm
  exact not_spare j hj

private theorem root_formula (C : Data d) {n : ℕ} {R : Radii n} {P : Program X n}
    (hR : Realized C.frame C.p1 R P) :
    match P with
    | .root τ f => ∀ y : X×X, f y=
        VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*τ,y.1),y.2)
    | .block .. => True := by
  cases hR with
  | root v hv f hf =>
    intro y
    rw [show 2*(v/2)=v by ring]
    exact hf y
  | append => trivial

/-- Root contraction with the actual radius of its one recorded row.
The reserved coordinate and all other inactive rows are untouched. -/
private theorem root_contract (C : Data d) (H : C.H=h+1)
    (τ : ℝ) (b : X×X→X) (e : Tape X 0≃Tape X 0)
    (he : ∀y,e y=VisitStackScaledPath.chart (.root τ b) y)
    (hE : Regular (chart (Slots.root (slot (p:=C.p) (h:=h) none))
      (List.nodup_singleton _) e))
    (hΔ : LipschitzWith (⟨264241152*C.q⁻¹^11*C.a,
      by have := C.frame.q_pos; have := C.pars.1; positivity⟩ : NNReal)
      (VisitStackMixedScale.mixedDisp .root (.root τ b))) :
    Contract C (chart (Slots.root (slot (p:=C.p) (h:=h) none))
      (List.nodup_singleton _) e) := by
  let k := slot (p:=C.p) (h:=h) none
  let r : Slots (M C.p h) 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  let E : S C≃S C := chart r hr e
  have hDiff : Differentiable ℝ E := (hE 1).1.1.differentiable (by simp)
  have hA : 90≤C.A := by have := C.hA; omega
  let sr : Fin (M C.p h)→ℝ := physicalRadius C.q
  let hs := fun (k : Fin (M C.p h))=>(bounds C.frame k).1.ne'
  let B : NNReal := ⟨264241152*C.q⁻¹^11*C.a,by
    have hq := C.frame.q_pos
    have ha := C.pars.1
    positivity⟩
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) sr hs)
  let g : S C→A C := fun y=>(E (L.symm y)).2-(L.symm y).2
  have hRad : ∀ j : Idx 0,sr (label r j)=relativeRadius .root j := by
    intro j
    exact at_slot C.q (none : Ix C.p h)
  have hRoot : LipschitzWith B (fun y=>readBlock k (g y)) :=
    V0808GainB2PreshearInverse.PhysicalRow.stamped E r hr .root (.root τ b) e he
      (():Idx 0) (fun _=>rfl) sr hs hRad hΔ
  have hRows (j : Fin (M C.p h)) : LipschitzWith B (fun y=>readBlock j (g y)) := by
    by_cases hj : j∈r.rows
    · have h : j=k := List.mem_singleton.mp hj
      simpa only [h] using hRoot
    · have hOff : (fun y=>readBlock j (g y))=fun _ : S C=>(0:X) := by
        funext y
        change readBlock j ((E (L.symm y)).2-(L.symm y).2)=0
        have heq : readBlock j (E (L.symm y)).2=readBlock j (L.symm y).2 :=
          (chart_off r hr e j hj (L.symm y)).1
        rw [map_sub,heq,sub_self]
      rw [hOff]
      exact (LipschitzWith.const (0:X)).weaken zero_le
  have hCard : (M C.p h:ℝ)≤C.q⁻¹ := by
    rw [show h=C.H-1 by omega]
    exact V0808GainFullCount.actual C
  have hBudget := V0808GainB2PreshearInverse.SmallBudget.actual hA C.k16 rfl C.cut hCard
  have hLip : (((((M C.p h):NNReal)+1)*B):ℝ)≤1/2 := by
    have hCoef : (((((M C.p h):NNReal)+1)*B):ℝ)=((M C.p h:ℝ)+1)*(264241152*C.q⁻¹^11*C.a) :=
      congrArg₂ (fun x z : ℝ=>(x+1)*z) (NNReal.coe_natCast (M C.p h)) rfl
    rw [hCoef]
    exact hBudget.2.trans (by norm_num)
  have hg (y : S C) : ‖fderiv ℝ g y‖≤1/2 :=
    (norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=y)
      (V0808GainB2WholePreshearActual.ScaledInverse.array_lip g hRows)).trans hLip
  have hUnit (j : Fin (M C.p h)) : |sr j|≤1 := by
    rw [abs_of_pos (bounds C.frame j).1]
    exact (bounds C.frame j).2
  intro a v hv
  exact V0808GainMultiplierContraction.actual E hDiff sr hs hUnit a v hv hg

set_option maxHeartbeats 1200000 in
theorem root_row (C : Data d) (H : C.H=h+1) (τ : ℝ)
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (hm : RootMaterial C E c τ) :
    Frame C E := by
  let k := slot (p:=C.p) (h:=h) none
  let r : Slots (M C.p h) 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨b,e,hEq,hWeight,_,hτ,hb,_,hBook⟩ := hm
  obtain ⟨j,hj⟩ := hBook (0 : Measure X)
  obtain ⟨he,hD,hI,_⟩ := VisitStackOriginalFullW.book_jets hj
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,_,hf,_,_,_,hMixed,_,_,_,_⟩ :=
    V0808GainPhysicalRootFibre.actual (depth:=h) hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode τ hτ
  have hb' (y : X×X) : b y=
      VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*τ,y.1),y.2) := hb y
  have hfb : f=b := funext fun y=>(root_formula C hf y).trans (hb' y).symm
  subst f
  have hReg := V0806ChronologicalRegularity.actual C .root (.root τ b) hf r hr e he
  have hE' : E=chart r hr e := hEq
  have hMixedPrice := V0808GainB2PreshearInverse.MixedPrice.actual hA C.k16 rfl C.cut
    (Nat.zero_le C.k) .root (.root τ b) hWeight hMixed hMixed
  have hContract := root_contract C H τ b e he hReg hMixedPrice
  obtain ⟨a,_,_,_,_,_,_,_,ha,_,hPhys,_⟩ := V0806InitialAmbientJets.actual (h:=h) C k hτ
  have hea : e=a := by
    apply Equiv.ext
    rintro ⟨x,z⟩
    have hBranch : e (x,z)=(x,b (x,z)) := he (x,z)
    have hMomentum := congrArg (fun v : X=>(x,v)) (hb' (x,z))
    exact Eq.trans hBranch (Eq.trans hMomentum (ha x z).symm)
  have hPrice : ChartPrice C E :=
    V0806FixedFourthRoutes.initial C hτ E (fun y=>by
      rw [hE',hea]
      exact hPhys y)
  have hoff : spare C∉r.rows := by
    intro hh
    exact not_spare none (List.mem_singleton.mp hh).symm
  refine ⟨0,r,hr,e,hE',hoff,hD,hI,?_,?_,?_,?_,hPrice⟩
  · rw [hE']
    exact pricedThird hReg (priced _ (hReg 2).1)
  · rw [hE']
    exact priced _ (hReg 2).2
  · exact hE'.symm ▸ hReg
  · exact hE'.symm ▸ hContract

private theorem local_tape_jets (C : Data d) (i : Clock C.p) (l : List (Clock C.p))
    (u : VisitLocalReadoutGrowth.UBox) (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (B : V0808GainRayRowBookWitness.LocalTape (h:=h) C i l u e) :
    ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm := by
  obtain ⟨_,_,_,_,_,_,_,hBook⟩ := B
  obtain ⟨_,hj⟩ := hBook (0 : Measure X)
  exact ⟨(VisitStackOriginalFullW.book_jets hj).2.1,
    (VisitStackOriginalFullW.book_jets hj).2.2.1⟩

theorem local_row (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (u : C.ClockChoice) (b : Option (Cube C.p)) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hm : LocalMaterial C H w u b E c) : Frame C E := by
  obtain ⟨hR,hP,hI,hQ⟩ := V0808GainChronologicalAnalyticSide.local_row C H w u b E c hm
  have hC := V0808GainChronologicalMultiplierCap.local_row C H w u b E c hm
  let i := VisitStackAuxiliaryCoefficientNodeAddress.root C w
  let l := List.ofFn (VisitStackAuxiliaryCoefficientNodeAddress.branch C H w).2
  have hl : (i.val::l).length≤h := by
    change (List.ofFn (VisitStackAuxiliaryCoefficientNodeAddress.branch C H w).2).length+1≤h
    rw [List.length_ofFn]
    exact w.property.1
  obtain ⟨e,he,hBook,_⟩ := hm
  obtain ⟨heD,heI⟩ := local_tape_jets C i.val l (V0808GainLiteralLocalAddress.box C H w u b) e hBook
  exact ⟨l.length+1,fullSlots i.val i.property (i.val::l) hl,rows_nodup _ _ _ _,
    e,he,local_spare C i.val i.property l hl,heD,heI,pricedThird hR hP,hI,hR,hC,hQ⟩

theorem entering_row (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hm : EnteringMaterial C H w E c) : Frame C E := by
  obtain ⟨hR,hP,hI,hQ⟩ := V0808GainChronologicalAnalyticSide.entering_row C H w E c hm
  have hC := V0808GainChronologicalMultiplierCap.entering_row C H w E c hm
  let i := VisitStackAuxiliaryCoefficientNodeAddress.root C w
  obtain ⟨k,l,_,hl,e,he,hBook,_⟩ := hm
  obtain ⟨heD,heI⟩ := local_tape_jets C i.val l (boxNode (outIndex k)) e hBook
  exact ⟨l.length+1,fullSlots i.val i.property (i.val::l) hl,rows_nodup _ _ _ _,
    e,he,local_spare C i.val i.property l hl,heD,heI,pricedThird hR hP,hI,hR,hC,hQ⟩

/-- Use on the exact E/c returned by AllChartBook.actual, excluding
only the full-tree star, which has its independent price proof. -/
theorem actual (C : Data d) (t : ℝ) (u : C.ClockChoice) (j : C.Idx)
    (hNonStar : j≠some none)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ) (hm : Material C t u j E c) :
    Frame C E := by
  cases j with
  | none => exact root_row C (height C) t E c hm
  | some j =>
    cases j with
    | none => exact (hNonStar rfl).elim
    | some j =>
      obtain ⟨i,b⟩ := j
      cases b with
      | none => exact root_row C (height C) (Quadrature.node ((2^C.p)^2) i.val/2) E c hm
      | some b =>
        obtain ⟨a,k⟩ := b
        cases k with
        | some b => exact local_row C (height C) (node C i a) u b E c hm
        | none =>
          by_cases hz : a.1.val=0
          · exact root_row C (height C) (Quadrature.node ((2^C.p)^2) i.val/2) E c
              (by simpa only [Material,ite_eq_left hz] using hm)
          · exact entering_row C (height C) (node C i a) E c
              (by simpa only [Material,ite_eq_right hz] using hm)

end
end ColdStartV13.V0808GainChronologicalBookFrame
#assert_standard_axioms ColdStartV13.V0808GainChronologicalBookFrame.actual
#assert_standard_axioms ColdStartV13.V0808GainChronologicalBookFrame.root_row
#assert_standard_axioms ColdStartV13.V0808GainChronologicalBookFrame.entering_row
#assert_standard_axioms ColdStartV13.V0808GainChronologicalBookFrame.local_row
