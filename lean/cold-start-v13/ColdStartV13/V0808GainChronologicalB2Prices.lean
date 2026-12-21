import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.V0808GainRayBookJoin
import ColdStartV13.V0808GainLiteralEnteringBook
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0806RawTraceRealization
import ColdStartV13.V0808GainSquareBills

/-! The extra upper square in the native B₂ mixed window, on the same
selected non-root chronological tape, is paid under both original
outer laws. The affine Book determines the full native map uniquely;
no independent B₂ certificate or quantitative window hypothesis is used. -/
namespace ColdStartV13.V0808GainChronologicalB2Prices
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitGrid (Clock Cube outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup)
open ColdStartV13.V0808GainRayRowBookWitness (LocalTape)
open ColdStartV13.V0808GainB2Pointwise (Certificate)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralEnteringBook (EnteringMaterial)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808GainB2SelectedAv (oldLikelihood)
open ColdStartV13.V0808GainUniformPhysicalTangent (uniform)
open ColdStartV13.V0808GainNativeWindowB2Charge (window)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthDensity (law)
open scoped ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def BoundChart (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) : Prop :=
  ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀y,(E y).1=y.1) ∧
    (∀y z,E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) z) ∧ Certificate C H E

theorem ray (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<h) (v : UBox)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (hBook : LocalTape (h:=h) C i l v e) :
    BoundChart C H (chart (fullSlots i hi (i::l) (Nat.succ_le_of_lt hl))
      (rows_nodup i hi (i::l) (Nat.succ_le_of_lt hl)) e) := by
  obtain ⟨a,ha,hD,hI,_,hE,hEi,hPos,_,hMove,hPack,_⟩ :=
    V0808GainRayBookJoin.actual C H i hi l hl v
  obtain ⟨_,hTrace⟩ := hBook.1
  obtain ⟨_,haTrace⟩ := ha.1
  have hEq : e=a := V0806RawTraceRealization.unique_chart i i hi l
    (Nat.succ_le_of_lt hl) 0 0 _ e a (hTrace 0 0) (haTrace 0 0)
  subst e
  exact ⟨hE,hEi,hPos,hMove,
    V0808GainB2Pointwise.local_ray C H i hi l hl v a hD hI hPos (hPack 0 0)⟩

theorem local_row (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (b : Option (Cube C.p)) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (hm : LocalMaterial C H w u b E c) :
    BoundChart C H E := by
  let i := root C w
  let l := List.ofFn (branch C H w).2
  have hl : l.length<h := by
    change (List.ofFn (branch C H w).2).length<h
    rw [List.length_ofFn]
    exact w.property.1
  obtain ⟨e,hE,hBook,_⟩ := hm
  rw [hE]
  exact ray C H i.val i.property l hl (box C H w u b) e hBook

theorem entering_row (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : EnteringMaterial C H w E c) : BoundChart C H E := by
  let i := root C w
  obtain ⟨j,l,_,hh,e,hE,hBook,_⟩ := hm
  have hl : l.length<h := hh
  rw [hE]
  exact ray C H i.val i.property l hl (boxNode (outIndex j)) e hBook

/-- Numerical prices for the actual weighted derivative square on any selected
local or positive-entering chart, not just a formal curvature-index promise.
The first term in NativeHighCostSplit.actual (unaugmented Hessian) is separate. -/
theorem paid (C : Data d) (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (w : N C.p h) (choice : C.ClockChoice)
    (hm : (∃ b,LocalMaterial C H w choice b E c) ∨ EnteringMaterial C H w E c)
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (row : C.Idx)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1) :
    let Λ := phaseLaw C.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
    let k := oldLikelihood C depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let ζθ := uniform ζ θ
    let τ := V0808GainSquareBills.τ C t row
    let V := fun s : ℝ=>∫⁻ p,∫⁻ y,window C H E ζ θ k τ s (max 10 p) y
      ∂observed Λ ζθ s (max 10 p) H E ∂bracketMeasure C.L
    (∫⁻s,V s ∂survivalMeasure d step)≤
      V0808GainSquareBills.P C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos ∧
    (∫⁻s,V s ∂law d step)≤
      V0808GainSquareBills.A C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
  intro Λ k hKL ζθ τ V
  let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
  have hChart : BoundChart C H E := by
    rcases hm with ⟨b,hb⟩ | he
    · exact local_row C H w choice b E c hb
    · exact entering_row C H w E c he
  obtain ⟨hE,hI,hP,hM,hB⟩ := hChart
  have hT : τ∈Icc (0:ℝ) (1/2) := V0808GainSquareBills.τ_mem C ht row
  have hτ : τ^2≤1 := (pow_le_pow_left₀ hT.1 hT.2 2).trans (by norm_num)
  exact ⟨V0808GainNativeHighCostSplit.scheduled_survival C H E hE hI hP hB hM
        depth hξ history step ht hτ choice ν Ipos ζ θ hKL,
      V0808GainNativeWindowB2Charge.scheduled C H E hE hI hP hB hM
        depth hξ history step ht hτ choice ν Ipos ζ θ hKL⟩

end
end ColdStartV13.V0808GainChronologicalB2Prices
#assert_standard_axioms ColdStartV13.V0808GainChronologicalB2Prices.ray
#assert_standard_axioms ColdStartV13.V0808GainChronologicalB2Prices.local_row
#assert_standard_axioms ColdStartV13.V0808GainChronologicalB2Prices.entering_row
#assert_standard_axioms ColdStartV13.V0808GainChronologicalB2Prices.paid
