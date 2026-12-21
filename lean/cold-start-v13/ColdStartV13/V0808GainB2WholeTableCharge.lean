import ColdStartV13.V0808GainB2WholeTable
import ColdStartV13.V0808GainPhysicalTaggedRead
import ColdStartV13.VisitStackOriginalNativeCurvatureBudget
import ColdStartV13.VisitStackOriginalInitialCurvatureBank
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitStackNativeReadAddress

/-! Actual B2 retained-table curvature charges at the original raw
compact restriction. Local row addresses share the exact native tags,
radii, physical parameters, and retained sample. The table's t²
factor applies only to its continuous initial address. -/
namespace ColdStartV13.V0808GainB2WholeTableCharge
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws (comparisonZ)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M Ix slot)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots atNode)
open ColdStartV13.VisitNativeChronologicalBridge (selectArray select_pair label relativeRadius)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackNativeCurvatureAddress (rawEnergy)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.GibbsCurvature
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius at_slot)
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 790000
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Actual chronological prefixes request precisely their original
diagonal radii, not the radii of an ambient surrogate chart. -/
theorem path_radius {F : Frame p q L (V (Fin d))} {i : Clock p}
    (hi : i∈rootIndices p) {l : List (Clock p)} {R : Radii l.length}
    {P : Program (V (Fin d)) l.length}
    (hTag : LiteralChronology (depth:=h) F i l R P) (hl : l.length≤h) (j : Idx l.length) :
    physicalRadius q (label (fullSlots i hi l hl) j)=relativeRadius R j := by
  induction hTag with
  | nil f => exact at_slot q (none : Ix p h)
  | @append l R P v hTag r hr a b f hr₀ ha hb hParent ih =>
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    cases j with
    | inl j => exact ih hl'.le j
    | inr j =>
      cases j
      · change physicalRadius q (slot (some (.inl (atNode i hi l hl'))))=r
        rw [at_slot,hr₀]
        change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
        rw [rayPath_rayAt]
      · change physicalRadius q (slot (some (.inr (atNode i hi l hl'))))=r
        rw [at_slot,hr₀]
        change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
        rw [rayPath_rayAt]

/-- The terminal W/G pair keeps its actual radius even with its
original independent signed row coefficients. -/
theorem tagged_radius {F : Frame p q L (V (Fin d))} {i k : Clock p}
    (hi : i∈rootIndices p) {l : List (Clock p)}
    {R : Radii (l.length+1)} {P : Program (V (Fin d)) (l.length+1)}
    (hTag : TaggedEndpoint (depth:=h) F i l R P) (hl : l.length+1≤h) (j : Idx (l.length+1)) :
    physicalRadius q (label (fullSlots i hi (k::l) hl) j)=relativeRadius R j := by
  cases hTag with
  | append hP r hr a b f hRad hParent =>
    let hl' : l.length<h := by omega
    cases j with
    | inl j => exact path_radius hi hP hl'.le j
    | inr j =>
      cases j
      · change physicalRadius q (slot (some (.inl (atNode i hi l hl'))))=r
        rw [at_slot,hRad]
        change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
        rw [rayPath_rayAt]
      · change physicalRadius q (slot (some (.inr (atNode i hi l hl'))))=r
        rw [at_slot,hRad]
        change radius q i (rayPath (rayAt i l hl'.le))=radius q i l
        rw [rayPath_rayAt]

private theorem weight_mono {D : Data d} (t : ℝ) (f : D.Idx→ℝ≥0∞) :
    weighted 0 f≤weighted t f := by
  unfold weighted
  simp only [zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,zero_mul,add_zero]
  exact self_le_add_right _ _

/-- Exactly the curvature premise of WholeTable.charged_row for
a real local endpoint at either of its physical W/G output tags. -/
theorem tagged_charge (D : Data d) (height : D.H=h+1)
    (i k : Clock D.p) (hi : i∈rootIndices D.p) (l : List (Clock D.p)) (hl : l.length+1≤h)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (hTag : TaggedEndpoint (depth:=h) D.frame i l R P) (hR : unitRadii R)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (choice : D.ClockChoice) (u : Times)
    (g₁ g₂ : ℝ) (x z : X) (y : ArraySpace (Total D.p D.H+1) d) :
    let r := fullSlots i hi (k::l) hl
    let y' : ArraySpace (Total D.p (h+1)+1) d :=
      (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let Htable := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
    ∀ H : Reads X (l.length+1)→X→ℝ, DiscreteH D.frame (gibbs (scaledPotential D.U D.a)) R H →
      ENNReal.ofReal (H (nativeRead R P (x,selectArray r raw.2)) z)≤
        (((l.length+1+1:ℕ):ℝ≥0∞)*Htable) := by
  intro r y' raw Htable H hH
  let μ := gibbs (scaledPotential D.U D.a)
  let draw₀ := draw g₁ g₂ (pack D.p h d raw)
  let V := fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z)
  have hRead : H (nativeRead R P (x,selectArray r raw.2)) z=
      rawEnergy D.frame μ i u g₁ g₂ draw₀ z (k::l) :=
    V0808GainPhysicalTaggedRead.Curvature.actual i k hi l hl R P hTag hR μ u g₁ g₂ raw z H hH
  have hBank : ENNReal.ofReal (rawEnergy D.frame μ i u g₁ g₂ draw₀ z (k::l))≤
      (((l.length+1+1:ℕ):ℝ≥0∞)*weighted 0 V) :=
    VisitStackOriginalNativeCurvatureBudget.actual D height i hi ht choice u g₁ g₂ x z y (k::l) hl
  rw [hRead]
  exact hBank.trans (mul_le_mul_of_nonneg_left (weight_mono (D:=D) t V) (by positivity))

/-- The initial root uses the literal root input and unit physical
radius. Its discrete Gram is exactly the same table's retained root
sum, not a bound on a chart re-inverted at the root alone. -/
theorem root_charge (D : Data d) (height : D.H=h+1)
    (f : X×X→X) {t : ℝ} (ht : t∈Icc 0 (1/2)) (choice : D.ClockChoice)
    (g₁ g₂ : ℝ) (x z : X) (y : ArraySpace (Total D.p D.H+1) d) :
    let P : Program X 0 := .root (1/2) f
    let r : Slots (M D.p h) 0 := .root (slot none)
    let y' : ArraySpace (Total D.p (h+1)+1) d :=
      (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let Htable := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
    (∀ j : Idx 0, physicalRadius D.q (label r j)=relativeRadius .root j) ∧
    ∀ H : Reads X 0→X→ℝ, DiscreteH D.frame (gibbs (scaledPotential D.U D.a)) .root H →
      ENNReal.ofReal (H (nativeRead .root P (x,selectArray r raw.2)) z)≤
        (((0+1:ℕ):ℝ≥0∞)*Htable) := by
  intro P r y' raw Htable
  refine ⟨fun _=>at_slot D.q (none : Ix D.p h),?_⟩
  intro H hH
  let μ := gibbs (scaledPotential D.U D.a)
  let w := draw g₁ g₂ (pack D.p h d raw)
  have hRaw : source g₁ g₂ w=pack D.p h d raw := realized g₁ g₂ _
  have hw : comparisonZ g₁ g₂ w=(r.pack raw).2 := congrArg (fun a : B D.p h d=>a.1.2) hRaw
  have hq := congrArg (fun v : X×X=>v.2) (select_pair r raw.1 raw.2)
  change (r.pack raw).2=selectArray r raw.2 at hq
  have hRead : nativeRead .root P (x,selectArray r raw.2)=(w.1.1,comparisonZ g₁ g₂ w) := by
    have hq' : (r.pack raw).2=(selectArray r raw.2 : X) := hq
    have hz : (selectArray r raw.2 : X)=comparisonZ g₁ g₂ w := hq'.symm.trans hw.symm
    have hPair : (x,(selectArray r raw.2 : X))=(w.1.1,comparisonZ g₁ g₂ w) := Prod.ext rfl hz
    have hRoute : nativeRead .root P (x,selectArray r raw.2)=(x,(selectArray r raw.2 : X)) :=
      VisitStackNativeReadAddress.routed_eq .root P _ _
    exact hRoute.trans hPair
  have hCanon : DiscreteH D.frame μ .root (fun a z=>initialGram D.frame μ a z z) := .root
  have hBank := VisitStackOriginalInitialCurvatureBank.actual D height t choice g₁ g₂ x z y
  let V := fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z)
  have hBound : ENNReal.ofReal (H (nativeRead .root P (x,selectArray r raw.2)) z)≤Htable := by
    rw [hRead,discreteH_unique D.frame μ hH hCanon]
    change ENNReal.ofReal (initialGram D.frame μ (w.1.1,comparisonZ g₁ g₂ w) z z)≤weighted t V
    rw [hBank,ENNReal.ofReal_sum_of_nonneg (fun a _=>VisitCoefficientRetainedRows.nonneg D ht choice _ _ _ _)]
    exact root_le D t V
  simpa only [Nat.zero_add,Nat.cast_one,one_mul] using hBound

#print axioms path_radius
#print axioms tagged_radius
#print axioms tagged_charge
#print axioms root_charge
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTableCharge.path_radius
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTableCharge.tagged_radius
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTableCharge.tagged_charge
#assert_standard_axioms ColdStartV13.V0808GainB2WholeTableCharge.root_charge
end
end ColdStartV13.V0808GainB2WholeTableCharge
