import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMarkBorel
import ColdStartV13.V0808GainChronologicalDisplacementPaid

/-! Charge both projected chronological marks together on the same
physical observed measure. No upper-mark premise: their two true
cost inputs are the paid raw displacement square and the paid Book
array lag. The constant nine is from the pointwise two-square sum. -/
namespace ColdStartV13.V0808GainChronologicalMarkPaid
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitActualAngularMixed (correction)
open VisitJointPhaseWhite (Joint)
open VisitTerminalCharts (clip clip_eq clip_mem)
open V0808GainStockScoreChronological (Admissible)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808PaidGainHessian (prior)
open OuterTableColumns (bracketMeasure)
open scoped ContDiff ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

private theorem measurable_unit_slice {U₀ V₀ : Type*} [MeasurableSpace U₀]
    [MeasurableSpace V₀] (f : U₀ → V₀)
    (hf : Measurable (fun z : Unit × U₀ => f z.2)) : Measurable f :=
  Measurable.comp (g := fun z : Unit × U₀ => f z.2) (f := @Prod.mk Unit U₀ ())
    hf (measurable_prodMk_left (x := ()))

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (H : C.H=h+1)
    (ζ : Reduction C.p C.H) (u : ℝ×ℝ→Fin (Total C.p (h+1))→ℝ)
    (mu : ∀i,Measurable (fun q=>u q i))
    (hMass : ∀q,∑i,(testedVector C (u q) i)^2≤4)
    {r : ℝ} (hr : 0<r)
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀z,D (atom (Fin.last (N C)) z).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k)
    (μ : Measure ℝ) {BW BH : ℝ≥0∞} :
    let s' := fun q : ℝ×ℝ=>clip (1/16) q.1
    let p' := fun q : ℝ×ℝ=>max 10 q.2
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := fun q=>column (height:=h) ζ₀ (s' q) (p' q)
    let w := fun q=>direction (h:=h) ζ₀ (u q) (s' q) (p' q)
    let I := (radial (h:=h) C).symm.toContinuousLinearMap
    let W := fun q=>correction (k (p' q)) (b q) (w q) E
    let F₁ := fun q=>firstMark (prior C) r D E (k (p' q)) (b q) (w q) (p' q)
    let F₂ := fun q=>secondMark (prior C) r D E I (k (p' q)) (b q)
    let Γ := fun q=>observed Λ ζ (s' q) (p' q) H E
    let Xq := fun q=>∫⁻y,ENNReal.ofReal (‖F₁ q y‖^2+‖F₂ q y‖^2) ∂Γ q
    let Wq := fun q=>∫⁻y,ENNReal.ofReal (‖W q y‖^2) ∂Γ q
    let Hq := fun q=>∫⁻y,ENNReal.ofReal (‖F₂ q y‖^2) ∂Γ q
    (∫⁻s,∫⁻p,Wq (s,p) ∂bracketMeasure C.L ∂μ)≤BW →
    (∫⁻s,∫⁻p,Hq (s,p) ∂bracketMeasure C.L ∂μ)≤BH →
    Measurable Xq ∧ (∫⁻s,∫⁻p,Xq (s,p) ∂bracketMeasure C.L ∂μ)≤9*(BW+BH) := by
  intro s' p' ζ₀ b w I W F₁ F₂ Γ Xq Wq Hq hW hH
  obtain ⟨mX,mW,mH⟩ := V0808GainChronologicalMarkBorel.actual C Λ H ζ Prod.fst Prod.snd
    measurable_fst measurable_snd u mu hr D E hE hI k mk hk
  have mHq : Measurable Hq := mH
  let : IsProbabilityMeasure (bracketMeasure C.L) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hΓ (q : ℝ×ℝ) :
      Xq q≤9*(Wq q+Hq q) := by
    let pw := p' q
    have hp : 10≤pw := le_max_left _ _
    have hs : s' q∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) _
    obtain ⟨hK,hKP,_⟩ := hk pw hp
    let f := fun y : S C=>ENNReal.ofReal (‖W q y‖^2)
    let g := fun y : S C=>ENNReal.ofReal (‖F₂ q y‖^2)
    have hB : Measurable g := by
      let k₀ := k pw
      let br := b q
      let wr := w q
      let zβ := VisitSparePhysical.precisionGain pw
      have c := V0808GainChronologicalFieldBorel.measured (prior C) hr D E hE hI
        (radial (h:=h) C).toContinuousLinearMap I (Fin.last (N C)) k mk
        (fun t hp=>⟨(hk t hp).1,(hk t hp).2.1⟩)
        (fun _ : Unit=>pw) measurable_const (fun _=>hp)
        (fun _=>zβ) measurable_const (fun _=>br) (fun _=>wr)
        (fun _=>measurable_const) (fun _=>measurable_const)
      have cm' : Measurable (fun w : Unit × S C => F₂ q w.2) := c.2.1
      have cm : Measurable (F₂ q) := measurable_unit_slice (F₂ q) cm'
      exact (cm.norm.pow_const 2).ennreal_ofReal
    calc
      Xq q≤∫⁻y,9*(f y+g y) ∂Γ q := by
        apply lintegral_mono
        intro y
        have h : ‖F₁ q y‖^2+‖F₂ q y‖^2≤9*(‖W q y‖^2+‖F₂ q y‖^2) :=
          V0808GainChronologicalHighMarkCharge.point C ζ₀ (u q) (hMass q) hs hp hr
            (prior C) D E hE hI hX hD hSp hShift (k pw) hK hKP y
        exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
          simp only [f,g,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9),ENNReal.ofReal_ofNat,
            ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)])
      _=9*(Wq q+Hq q) := by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ hB]
  have hPrec (s : ℝ) :
      (∫⁻p,Xq (s,p) ∂bracketMeasure C.L)≤
        9*((∫⁻p,Wq (s,p) ∂bracketMeasure C.L)+(∫⁻p,Hq (s,p) ∂bracketMeasure C.L)) := by
    refine (lintegral_mono (fun p=>hΓ (s,p))).trans_eq ?_
    have hm : Measurable (fun p : ℝ => Hq (s,p)) :=
      Measurable.comp (g := Hq) (f := Prod.mk s) mHq measurable_prodMk_left
    rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ hm]
  refine ⟨mX,(lintegral_mono hPrec).trans ?_⟩
  have houter : Measurable (fun s => ∫⁻p,Hq (s,p) ∂bracketMeasure C.L) :=
    mHq.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ houter]
  exact mul_le_mul' le_rfl (add_le_add hW hH)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMarkPaid.actual
end
end ColdStartV13.V0808GainChronologicalMarkPaid
