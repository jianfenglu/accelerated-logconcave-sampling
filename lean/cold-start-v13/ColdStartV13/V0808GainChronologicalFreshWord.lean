import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLocalCost
import ColdStartV13.V0808GainChronologicalSelectedFresh
import ColdStartV13.V0808GainBookTrueWord
import ColdStartV13.V0808GainBookRestrict

/-! Actual simultaneous payment of all local marks in one exact native
chronological Word. Every induction step uses that node's original
clock and its own physical W/G pair. Γ never changes in the recursion. -/
namespace ColdStartV13.V0808GainChronologicalFreshWord
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackLocalReferenceFactor (pairDefect)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot not_spare slot_inj)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.V0808GainBookTrueWord (Word)
open ColdStartV13.VisitGrid (Clock time tilt tAt θAt out_coords outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GibbsCurvature
open ColdStartV13.V0808GainChronologicalAnchorRead (zero_length_off zero_reduction_off zeroReduction)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.V0808GainChronologicalLocalCost (localCost)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" => Tape X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "μC" C:max => gibbs (scaledPotential (Data.U C) (Data.a C))

/-- Every visited W/G label is a nonroot, nonspare physical coordinate. -/
def LocalZero (C : Data d) (b : Fin (M C.p h)→ℝ) : Prop :=
  ∀ w : N C.p h,
    b (slot (some (.inl w)))=0 ∧ b (slot (some (.inr w)))=0

theorem zero_length (C : Data d) (ζ : Reduction C.p (h+1)) (q : ℝ) :
    LocalZero C (column ζ 0 q) := by
  intro w
  exact ⟨zero_length_off ζ q _ (not_spare _),zero_length_off ζ q _ (not_spare _)⟩

theorem zero_reduction (C : Data d) (ζ : Reduction C.p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) :
    LocalZero C (column (scaledReduction ζ zeroReduction) s q) := by
  intro w
  exact ⟨zero_reduction_off C.p1 ζ hs hq _ (fun h=>by cases slot_inj h) (not_spare _),
    zero_reduction_off C.p1 ζ hs hq _ (fun h=>by cases slot_inj h) (not_spare _)⟩

set_option linter.unusedVariables false in
theorem sum_uniform (target : ℕ) :
    ∃ Amin : ℕ, ∀ {h d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
        (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
        (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
        {l : List (Clock C.p)} {R : Radii l.length} {P : Program (Space d) l.length}
        {c : Tape (Space d) l.length≃Tape (Space d) l.length}
        {j : Fin (l.length+1)→Tape (Space d) l.length→ℝ},
      Word C i (μC C) h l R P c j →
      ∀ (hl : l.length≤h),
      let slots := fullSlots i hi l hl
      let E₀ := chart slots (rows_nodup i hi l hl) c
      let b := column ζ s q
      LocalZero C b →
      ∀ K : State d (M C.p h)→ReadIdx l.length→Space d, Continuous K →
        (∀ z,Marked (μC C) R P c j (slots.pack (E₀ z))
          ((fderiv ℝ (rawLog (μC C) (raw k b)) z).comp slots.fill) (K (E z))) →
      localCost (fun a y=>K y a) (observed Λ ζ s q rfl E)≤
        (l.length:ℝ≥0∞)*ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨Amin,hPay⟩ := V0808GainChronologicalSelectedFresh.actual_uniform target
  refine ⟨Amin,?_⟩
  intro h d C hA H i hi Λ _ ζ s q hs hq E hE k hk hkP l R P c j W
  induction W with
  | nil f θ ht hθ hM hF hI =>
    intro hl slots E₀ b hZero K hK hMarked
    simp [localCost]
  | @append l R P c j W v f θ hθ hM hF hI hParent ih =>
    intro hl slots E₀ b hZero K hK hMarked
    let hl' : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hl'
    let K₀ := fun y a=>K y (.inl a)
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    let F := rawLog (μC C) (raw k b)
    let Γ := observed Λ ζ s q rfl E
    let ε := ENNReal.ofReal ((base C)⁻¹^target)
    let g := endpoint (C.q^2)
    have hK₀ : Continuous K₀ := by
      refine continuous_pi (fun a=>?_)
      exact (continuous_apply (Sum.inl a : ReadIdx (l.length+1))).comp hK
    have hFθ : f=fun y=>θ y.1 y.2 := funext (fun y=>(hθ y).symm)
    subst f
    have hLeft z := V0808GainBookRestrict.left C i hi v l hl' (μC C) R P c j hr.1
      (r*g) (r*0) θ (fun y=>θ y.1 y.2)
      (fun y=>pairDefect (μC C) r g 0 (θ (center P y.1)) (center P y.1) y.2)
      z (fderiv ℝ F z) (K (E z)) (hMarked z)
    have hL := ih hl'.le hZero K₀ hK₀ hLeft
    have hClock :
        time C.p (C.q^2) (boxNode (outIndex v)).2.1=g ∧
        tilt (C.q^2) C.L (boxNode (outIndex v)).2.2=0 :=
      out_coords C.p1 v (C.q^2) C.L
    let j₁ : Fin (l.length+2)→Tape (Space d) (l.length+1)→ℝ :=
      Fin.snoc (fun a y=>j a y.1)
        (fun y=>pairDefect (μC C) r g 0 (θ (center P y.1)) (center P y.1) y.2)
    have hStep := hPay C hA H i v hi l hl' (boxNode (outIndex v)) θ hM Λ ζ hs hq
      E hE k hk hkP R P c j₁ K hK (hZero w).1 (hZero w).2
    simp only [hClock.1,hClock.2] at hStep
    have hR := hStep hMarked
    change localCost (fun a y=>K₀ y a) Γ+
        (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (.inr a)‖^2) ∂Γ)≤
      ((l.length+1:ℕ):ℝ≥0∞)*ε
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hL hR

set_option linter.unusedVariables false in
theorem sum (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
        (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
        (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
        {l : List (Clock C.p)} {R : Radii l.length} {P : Program (Space d) l.length}
        {c : Tape (Space d) l.length≃Tape (Space d) l.length}
        {j : Fin (l.length+1)→Tape (Space d) l.length→ℝ},
      Word C i (μC C) h l R P c j →
      ∀ (hl : l.length≤h),
      let slots := fullSlots i hi l hl
      let E₀ := chart slots (rows_nodup i hi l hl) c
      let b := column ζ s q
      LocalZero C b →
      ∀ K : State d (M C.p h)→ReadIdx l.length→Space d, Continuous K →
        (∀ z,Marked (μC C) R P c j (slots.pack (E₀ z))
          ((fderiv ℝ (rawLog (μC C) (raw k b)) z).comp slots.fill) (K (E z))) →
      localCost (fun a y=>K y a) (observed Λ ζ s q rfl E)≤
        (l.length:ℝ≥0∞)*ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A,hA⟩ := sum_uniform target
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalFreshWord
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshWord.sum
#print axioms ColdStartV13.V0808GainChronologicalFreshWord.sum

#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshWord.sum_uniform
