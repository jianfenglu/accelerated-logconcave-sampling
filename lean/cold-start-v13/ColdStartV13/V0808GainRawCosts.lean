import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawJoint
import ColdStartV13.V0808GainWideK
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical

/-! Exact two square costs at one deterministic original length.
The W inequality uses the physical weighted table and the already
selected chart. The K equality is to the score-only table entry,
not a likelihood or price assumption and not the full Hessian bank. -/
namespace ColdStartV13.V0808GainRawCosts
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808GainRawKernel (Param x s β e)
open ColdStartV13.VisitCoefficientPhysicalPath (full)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitCoefficientWeightedTable (weighted billRows history)
open ColdStartV13.VisitCoefficientOmegaPrice (table)
open ColdStartV13.VisitActualPathHessianPrice (pathRead pathRadius pathFrame)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.V0808PaidGainHessian (root)
open ColdStartV13.V0808GainRawJoint (Tape score)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

private abbrev center {m : ℕ} (D : ArraySpace m d →L[ℝ] X) : State d m →L[ℝ] X :=
  ContinuousLinearMap.fst ℝ _ _ + D.comp (ContinuousLinearMap.snd ℝ _ _)

def average (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (F : Tape C→ℝ≥0∞) (ℓ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ p,let u : Param d := ((ℓ,x),p)
    ∫⁻ y,F (u,y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β u) (e C ζ u)) (β u)).fst
    ∂bracketMeasure C.L ∂Λ.fst

theorem average_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (F : Tape C→ℝ≥0∞) (hF : Measurable F) :
    Measurable (average C Λ ζ F) := by
  obtain ⟨J,hJ,hJLaw⟩ := V0808GainRawKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let G : Param d→ℝ≥0∞ := fun u=>∫⁻ y,F (u,y) ∂J u
  have hG : Measurable G := hF.lintegral_kernel_prod_right'
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  have hI : Measurable (fun a : ℝ×X=>∫⁻ p,G (a,p) ∂bracketMeasure C.L) := hG.lintegral_prod_right'
  have hO : Measurable (fun ℓ : ℝ=>∫⁻ x,∫⁻ p,G ((ℓ,x),p) ∂bracketMeasure C.L ∂Λ.fst) :=
    hI.lintegral_prod_right'
  convert hO using 1
  funext ℓ
  apply lintegral_congr; intro x
  apply lintegral_congr; intro p
  exact congrArg (fun μ : Measure (ArraySpace (Total C.p C.H+1) d)=>
    ∫⁻ y,F (((ℓ,x),p),y) ∂μ) (hJLaw ((ℓ,x),p)).symm

def state (C : Data d) (H : C.H=h+1) (w : Tape C) : State d (M C.p h) :=
  take H (x w.1,w.2)

def perturb (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h)) (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (a : Tape C) :
    ArraySpace (M C.p h) d :=
  displacement E (w (s a.1) (max 10 a.1.2)) (state C H a) (score C Λ ζ a)

theorem W (C : Data d) (H : C.H=h+1) {t ℓ : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (hℓ : ℓ∈Icc (0:ℝ) (1/16))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h))
    (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (hMass : ∀ p,10≤p→∑ i,(w ℓ p i)^2≤4)
    (hW : ∀ (x z : X) (y : ArraySpace (Total C.p C.H+1) d)
      (b : Fin (M C.p h)→ℝ), (∑ i,(b i)^2≤4) →
      ENNReal.ofReal (‖displacement E b (take H (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted t (fun i=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x i y z))) :
    average C Λ ζ (fun a=>ENNReal.ofReal (‖perturb C H Λ ζ E w a‖^2)) ℓ≤
      ENNReal.ofReal (C.q⁻¹^100*C.a)*table C ht u Λ ζ ℓ := by
  let B := ENNReal.ofReal (C.q⁻¹^100*C.a)
  let J x p := (sourceRetainedJoint (Λ.condKernel x)
    (axis (β ((ℓ,x),p)) (e C ζ ((ℓ,x),p))) (β ((ℓ,x),p))).fst
  change _≤B*_
  refine le_trans ?_ (mul_le_mul' le_rfl (history C ht u Λ ζ hℓ))
  rw [←lintegral_const_mul' B _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change _ ≤ B * ∫⁻ p, billRows C t u (Λ.condKernel x) x ζ ℓ (max 10 p) ∂bracketMeasure C.L
  rw [←lintegral_const_mul' B _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  let q := max 10 p
  change (∫⁻ y,ENNReal.ofReal (‖perturb C H Λ ζ E w (((ℓ,x),p),y)‖^2) ∂J x p)≤_
  have hE : e C ζ ((ℓ,x),p)=full (β ((ℓ,x),p)) (VisitCoefficientPhysicalPath.retained C.p C.H ζ ℓ) := by
    unfold e s
    rw [show (((ℓ,x),p) : Param d).1.1=ℓ from rfl,clip_eq hℓ]
  have hEq : J x p=(sourceRetainedJoint (Λ.condKernel x)
      (axis (β ((ℓ,x),p)) (full (β ((ℓ,x),p))
        (VisitCoefficientPhysicalPath.retained C.p C.H ζ ℓ))) (β ((ℓ,x),p))).fst := by
    unfold J;rw [hE]
  rw [hEq]
  refine le_trans ?_ (mul_le_mul' le_rfl
    (VisitStackAuxiliaryFixedLengthHstarPayoff.actual C ht u (Λ.condKernel x) x ζ hℓ (le_max_left 10 p)))
  rw [←lintegral_const_mul' B _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  have hVol : s (((ℓ,x),p) : Param d)=ℓ := clip_eq hℓ
  unfold perturb score state
  dsimp only
  rw [hVol,hE]
  exact hW x (readMark C (Λ.condKernel x) ζ ℓ q y) y (w ℓ q) (hMass q (le_max_left _ _))

theorem K (C : Data d) (H : C.H=h+1) {t ℓ : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) (hℓ : ℓ∈Icc (0:ℝ) (1/16))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h))
    (D : ArraySpace (M C.p h) d→L[ℝ]X) {r : ℝ} (hr : 0<r)
    (hR : r=pathRadius (C.w t u j).d)
    (hC : ∀ x y,center D (E (take H (x,y)))=
      pathRead x (C.w t u j).d (C.obs t u j x) (keep y)) :
    average C Λ ζ (fun a=>ENNReal.ofReal (‖root C r hr (center D (E (state C H a)))
      (score C Λ ζ a)‖^2)) ℓ=C.Z ht u Λ ζ j ℓ := by
  subst r
  rw [←V0808GainWideK.point C ht u Λ ζ hℓ j]
  apply lintegral_congr; intro x
  apply lintegral_congr; intro p
  let q : Param d := ((ℓ,x),p)
  have he : e C ζ q=full (β q) (VisitCoefficientPhysicalPath.retained C.p C.H ζ ℓ) := by
    unfold e s
    rw [show q.1.1=ℓ from rfl,clip_eq hℓ]
  change (∫⁻ y,ENNReal.ofReal (‖root C _ hr (center D (E (take H (x,y))))
    (score C Λ ζ (q,y))‖^2) ∂(sourceRetainedJoint (Λ.condKernel x)
      (axis (β q) (e C ζ q)) (β q)).fst)=_
  rw [he]
  apply lintegral_congr; intro y
  unfold score
  rw [he,hC]
  exact (V0808GainWideK.mark_frame C ht u (Λ.condKernel x) x ζ ℓ (max 10 p) j y).symm

#print axioms W
#assert_standard_axioms ColdStartV13.V0808GainRawCosts.W
#print axioms K
#assert_standard_axioms ColdStartV13.V0808GainRawCosts.K
end
end ColdStartV13.V0808GainRawCosts
