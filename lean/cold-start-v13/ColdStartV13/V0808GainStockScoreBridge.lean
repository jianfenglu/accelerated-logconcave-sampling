import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStockChartIdentity
import ColdStartV13.V0806ScoreSelector
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0808GainLiteralEnteringBook
import ColdStartV13.V0808GainBookCenter
import ColdStartV13.V0808GainBookHilbertPoint
import ColdStartV13.V0808GainB2WholeTableCharge

/-! Reuse the original V08.06 position/array price on the V08.08
selected tape. Both models agree on every original chronological
raw/observed row; all ambient complementary slots remain unchanged.
No density is identified merely from the affine center. -/
namespace ColdStartV13.V0808GainStockScoreBridge
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackFullSourceLaw (fitted observedLog rawLog)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitNativeChronologicalBridge
  (label assignedRadius assignedRadius_at assignedRadius_pos relativeRadius)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalK (prefixCoeff addPair observed)
open ColdStartV13.V0808GainRayRowBookWitness (LocalTape)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralEnteringBook (EnteringMaterial)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitNativeArrayBilinear (G array_covector)
open ColdStartV13.VisitStackOriginalWeightedScore (difference dA)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitStackScheduledReference (heat_eq)
open ColdStartV13.VisitStackConditionalReference (heat heat_pos)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
variable {d h m n p : ℕ}
local notation "X" => Space d

export V0808GainStockChartIdentity (slots Read)

theorem chart_eq (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox)
    (e e' : Tape X (l.length+1)≃Tape X (l.length+1))
    (hTape : LocalTape (h:=h) C i l u e) (hRead : Read C i l hl u e') :
    chart (V0808GainPhysicalSlots.fullSlots i hi (j::l) hl)
      (V0808GainPhysicalSlots.rows_nodup i hi (j::l) hl) e =
      fitted (VisitStackAuxiliaryFullChronology.fullSlots i hi (j::l) hl)
        (VisitStackAuxiliaryFullChronology.rows_nodup i hi (j::l) hl) e' := by
  obtain ⟨_,he⟩ := hTape.1
  exact V0808GainStockChartIdentity.chart_eq C i j hi l hl u e e' he hRead

theorem local_chart (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (u : C.ClockChoice) (b : Option (Cube C.p))
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : LocalMaterial C H w u b E c) :
    let i := root C w
    let l := List.ofFn (branch C H w).2
    let hl : l.length+1≤h := by rw [List.length_ofFn]; exact w.property.1
    ∀(e : Tape X (l.length+1)≃Tape X (l.length+1)),Read C i.val l hl (box C H w u b) e →
    E=fitted (VisitStackAuxiliaryFullChronology.fullSlots i.val i.property (i.val::l) hl)
      (VisitStackAuxiliaryFullChronology.rows_nodup i.val i.property (i.val::l) hl) e := by
  intro i l hl e he
  obtain ⟨a,hA,hTape,_⟩ := hE
  exact hA.trans (chart_eq C i.val i.val i.property l hl (box C H w u b) a e hTape he)

theorem entering_chart (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : EnteringMaterial C H w E c) :
    let i := root C w
    ∃ (k : Clock C.p) (l : List (Clock C.p)) (hl : l.length+1≤h),
      List.ofFn (branch C H w).2=k::l ∧
      ∀(e : Tape X (l.length+1)≃Tape X (l.length+1)),
        Read C i.val l hl (VisitCoefficientLocalPiolaChart.times true (V0806BookSchedule.clock k)) e →
        E=fitted (VisitStackAuxiliaryFullChronology.fullSlots i.val i.property (i.val::l) hl)
          (VisitStackAuxiliaryFullChronology.rows_nodup i.val i.property (i.val::l) hl) e := by
  intro i
  obtain ⟨k,l,hPath,hl,a,hA,hTape,_⟩ := hE
  refine ⟨k,l,hl,hPath,fun e he=>hA.trans ?_⟩
  rw [V0806BookSchedule.clock_eq C.p1] at he
  exact chart_eq C i.val i.val i.property l hl (boxNode (outIndex k)) a e hTape he

/-- That same row specification gives the midpoint of the thermal
reference for the retained physical coefficient, not a new coefficient. -/
theorem pinned_center (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hPin : V0806ScoreSelector.Pinned C h i l u R P e)
    (D : ArraySpace (M C.p h) d→L[ℝ]X) :
    let s := VisitStackAuxiliaryFullChronology.fullSlots i hi (j::l) hl
    let r := radius C.q i l
    let a := time C.p (C.q^2) u.2.1
    let b := tilt (C.q^2) C.L u.2.2
    (∀ y : State d (M C.p h),D y.2=observed (addPair (prefixCoeff C.q i l) (r*a) (r*b)) (s.pack y)) →
    ∀ y : State d (M C.p h),center P (s.pack y)=y.1+D y.2 := by
  intro s r a b hD
  obtain ⟨R₀,P₀,f,_,hLit,_,hP⟩ := hPin.2.1
  rw [hP]
  exact V0808GainBookCenter.exact C i hLit (r*a) (r*b) f s D hD

/-- The stock diagonal equals the ambient physical diagonal on every
active slot of the exact original tape. No off-tape equality is claimed. -/
theorem pinned_radius (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hPin : V0806ScoreSelector.Pinned C h i l u R P e) (k : Idx (l.length+1)) :
    let s := VisitStackAuxiliaryFullChronology.fullSlots i hi (j::l) hl
    assignedRadius s R (label s k)=V0808GainB2WholeTable.Radius.physicalRadius C.q (label s k) := by
  intro s
  rw [assignedRadius_at s (VisitStackAuxiliaryFullChronology.rows_nodup i hi (j::l) hl)]
  obtain ⟨R₀,P₀,_,_,hLit,hR,_⟩ := hPin.2.1
  have hs : s=V0808GainPhysicalSlots.fullSlots i hi (j::l) hl := (slots i hi (j::l) hl).symm
  rw [hR,hs]
  let hl' : l.length<h := Nat.lt_of_succ_le hl
  cases k with
  | inl k => exact (V0808GainB2WholeTableCharge.path_radius hi hLit hl'.le k).symm
  | inr k =>
    cases k
    · change radius C.q i l=V0808GainB2WholeTable.Radius.physicalRadius C.q
        (slot (some (.inl (V0808GainPhysicalSlots.atNode i hi l hl'))))
      rw [V0808GainB2WholeTable.Radius.at_slot]
      exact congrArg (radius C.q i) (rayPath_rayAt i l hl'.le).symm
    · change radius C.q i l=V0808GainB2WholeTable.Radius.physicalRadius C.q
        (slot (some (.inr (V0808GainPhysicalSlots.atNode i hi l hl'))))
      rw [V0808GainB2WholeTable.Radius.at_slot]
      exact congrArg (radius C.q i) (rayPath_rayAt i l hl'.le).symm

/-- The original angular residual has exactly the array component of
the stock V08.06 joint score cost. Discard only the nonnegative
position square. This is pointwise under every actual observed law. -/
theorem lag_le_cost (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n)
    (ρ : ℝ) (hρ : 0<ρ) (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (D : ArraySpace m d→L[ℝ]X) (hD : ∀ y : State d m,center P (r.pack y)=y.1+D y.2)
    (hE : ContDiff ℝ 3 (fitted r hr e)) (hI : ContDiff ℝ 3 (fitted r hr e).symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀ z,0<k z) (b : Fin m→ℝ) (y : State d m) :
    let E := fitted r hr e
    let L := fun z=>Real.log (VisitChartContinuity.obs E (raw k b) z/ref μ (ρ^2) D z)
    let K := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
    ENNReal.ofReal (‖K.symm (G L y-lift b (Z k b E y))‖^2) ≤
      V0806ObservedPhysicalScores.cost μ R P ρ r hr e (raw k b) y := by
  intro E L K
  let f := raw k b
  have hL : L=observedLog μ P ρ r hr e f := by
    funext z
    have hn := (VisitChartContinuity.det_inverse (C:=E.symm)
      (hI.differentiable (by norm_num)) (hE.differentiable (by norm_num)) z).1
    have hObs : 0 < VisitChartContinuity.obs E f z :=
      mul_pos (abs_pos.mpr hn) ((raw_jets k hk hPos b).2 _)
    have hRef : 0<ref μ (ρ^2) D z := by
      change 0<HeatEquation.density μ (ρ^2) (z.1+D z.2)*stdDensity z.2
      rw [←heat_eq]
      exact mul_pos (heat_pos μ hρ _) (stdDensity_pos _)
    change Real.log (VisitChartContinuity.obs E f z/ref μ (ρ^2) D z)=_
    rw [Real.log_div hObs.ne' hRef.ne']
    unfold observedLog
    rw [V0808GainBookHilbertPoint.reference μ P ρ r hr D hD z]
    rfl
  have ha : G L y-lift b (Z k b E y)=dA (difference μ P ρ r hr e f y) := by
    rw [hL,show Z k b E y=VisitGainNativeSpare.momentum k b (E.symm y) from rfl,
      ←V0808GainBookHilbertPoint.raw_array μ k hk hPos b (E.symm y)]
    apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left,array_covector,array_covector]
    unfold dA difference
    rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,_root_.sub_apply]
    rfl
  rw [ha]
  apply ENNReal.ofReal_le_ofReal
  exact le_add_of_nonneg_left (sq_nonneg _)

#assert_standard_axioms ColdStartV13.V0808GainStockScoreBridge.chart_eq
#assert_standard_axioms ColdStartV13.V0808GainStockScoreBridge.local_chart
#assert_standard_axioms ColdStartV13.V0808GainStockScoreBridge.entering_chart
#assert_standard_axioms ColdStartV13.V0808GainStockScoreBridge.pinned_center
#assert_standard_axioms ColdStartV13.V0808GainStockScoreBridge.pinned_radius
#assert_standard_axioms ColdStartV13.V0808GainStockScoreBridge.lag_le_cost
end
end ColdStartV13.V0808GainStockScoreBridge
