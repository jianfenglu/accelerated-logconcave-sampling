import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.V0808GainVelocityBorel
import ColdStartV13.V0808GainSquareBills
import ColdStartV13.V0808GainChronologicalDirectObserved
import ColdStartV13.V0808GainStockScoreChronological
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! Original high-mark displacement on both length laws. Match the
ambient observed W to the same paid raw tape, on the exact compact
column and native normalized old score. -/
namespace ColdStartV13.V0808GainChronologicalDisplacementPaid
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take measurable_take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost measurable_cost)
open VisitStackAuxiliaryFixedLengthNativeMark (at_keep)
open VisitCoefficientWeightedTable (weighted)
open VisitSparePhysical (precisionGain)
open VisitTerminalCharts (clip_eq)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open V0808GainRawJoint (Tape score)
open V0808GainRawKernel (Param β e s)
open V0808GainRawCosts (average_meas state perturb)
open V0808GainSquareBills (τ P A)
open V0808GainAvTail (bill)
open V0808GainStockScoreChronological (Admissible)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitLengthDensity (law hi)
open OuterTableColumns (bracketMeasure)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {d h : ℕ}
local notation "X" => Space d

/-- At retained length, the original bracket-average W square equals
the paid raw-tape W on the same kept chart. -/
theorem exact_cost (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : ContDiff ℝ 3 E) (hI : Continuous E.symm)
    (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (hw : ∀i,Measurable (fun q : ℝ×ℝ=>w q.1 q.2 i))
    (k : ℝ→Joint X→ℝ) (hk : Admissible Λ k) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    (∫⁻p,let p' := max 10 p
      let b := column (H ▸ ζ : Reduction C.p (h+1)) s p'
      ∫⁻y,cost E (w s p') b (k p') p' y ∂observed Λ ζ s p' H E ∂bracketMeasure C.L)=
      V0808GainRawCosts.average C Λ ζ (fun a=>ENNReal.ofReal (‖perturb C H Λ ζ E w a‖^2)) s := by
  let F := fun a : Tape C=>ENNReal.ofReal (‖perturb C H Λ ζ E w a‖^2)
  have hF : Measurable F := ((V0808GainVelocityBorel.perturb_meas C H Λ ζ E hE w hw).norm.pow_const 2).ennreal_ofReal
  obtain ⟨J,hJ,hJLaw⟩ := V0808GainRawKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let Q := fun q : X×ℝ=>∫⁻y,F (((s,q.1),q.2),y) ∂J ((s,q.1),q.2)
  have hQ : Measurable Q :=
    hF.lintegral_kernel_prod_right'.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd)
  let prec : Measure ℝ := bracketMeasure C.L
  let : SFinite prec := by unfold prec bracketMeasure; infer_instance
  have hEq (p : ℝ) :
      (∫⁻y,cost E (w s (max 10 p)) (column (H ▸ ζ : Reduction C.p (h+1)) s (max 10 p))
          (k (max 10 p)) (max 10 p) y ∂observed Λ ζ s (max 10 p) H E)=∫⁻x,Q (x,p) ∂Λ.fst := by
    let q := max 10 p
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s q
    have hq : 10≤q := le_max_left _ _
    obtain ⟨hK,hKP,hLaw⟩ := hk q hq
    let G := cost E (w s q) b (k q) q
    have mG : Measurable G := measurable_cost E (hE.of_le (by norm_num)) hI _ _ _ hK hKP q
    change (∫⁻y,G y ∂observed Λ ζ s q H E)=_
    rw [VisitStackAuxiliaryFixedLengthObservedLaw.wide_integral Λ ζ s q H E hE.continuous.measurable G mG]
    apply lintegral_congr_ae
    filter_upwards [at_keep Λ C.p1 ζ H hs hq E (k q) hK hKP hLaw] with x hx
    let v : Param d := ((s,x),p)
    have he : e C ζ v=VisitCoefficientPhysicalPath.full (β v) (VisitCoefficientPhysicalPath.retained C.p C.H ζ s) := by
      unfold e V0808GainRawKernel.s
      rw [show v.1.1=s from rfl,clip_eq hs]
    change _=∫⁻y,F (v,y) ∂J v
    rw [hJLaw v,he]
    apply lintegral_congr
    intro y
    unfold G F cost perturb state score
    dsimp only
    have hClip : V0808GainRawKernel.s v=s := clip_eq hs
    rw [E.symm_apply_apply,hx y,hClip,he]; rfl
  change (∫⁻p,∫⁻y,cost E (w s (max 10 p)) (column (H ▸ ζ : Reduction C.p (h+1)) s (max 10 p))
      (k (max 10 p)) (max 10 p) y ∂observed Λ ζ s (max 10 p) H E ∂prec)=_
  simp_rw [hEq]
  rw [←lintegral_prod_symm Q hQ.aemeasurable,lintegral_prod Q hQ.aemeasurable]
  unfold V0808GainRawCosts.average
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  unfold Q
  rw [hJLaw]; rfl

/-- The original upper displacement square on both native laws is
paid at the stock chronological a-scaled tariff. Both actual gain
directions meet the existing mass-four requirement. -/
theorem both (C : Data d) (H : C.H=h+1) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H) (E : State d (M C.p h)≃State d (M C.p h))
    (hE : ContDiff ℝ 3 E) (hI : Continuous E.symm)
    (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (hw : ∀i,Measurable (fun q : ℝ×ℝ=>w q.1 q.2 i))
    (hMass : ∀ ℓ∈Icc (0:ℝ) (1/16),∀p,10≤p→∑i,(w ℓ p i)^2≤4)
    (hW : ∀ (x z : X) (y : ArraySpace (Total C.p C.H+1) d)
      (b : Fin (M C.p h)→ℝ), (∑i,(b i)^2≤4) →
      ENNReal.ofReal (‖displacement E b (take H (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted t (fun i=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x i y z)))
    (k : ℝ→Joint X→ℝ) (hk : Admissible Λ k) :
    let U := fun ℓ=>∫⁻p,let p' := max 10 p
      let b := column (H ▸ ζ : Reduction C.p (h+1)) ℓ p'
      ∫⁻y,cost E (w ℓ p') b (k p') p' y ∂observed Λ ζ ℓ p' H E ∂bracketMeasure C.L
    (∫⁻ℓ,U ℓ ∂survivalMeasure d step)≤P C*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻ℓ,U ℓ ∂law d step)≤A C*ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  intro U
  let W := V0808GainRawCosts.average C Λ ζ (fun a=>ENNReal.ofReal (‖perturb C H Λ ζ E w a‖^2))
  let K := fun ℓ=>ENNReal.ofReal ((τ C t j)^2)*C.Z ht u Λ ζ j ℓ
  have mW : Measurable W := average_meas C Λ ζ _ ((V0808GainVelocityBorel.perturb_meas C H Λ ζ E hE w hw).norm.pow_const 2).ennreal_ofReal
  have mK : Measurable K := measurable_const.mul (C.measurable_Z ht u Λ ζ j)
  have hP (ℓ : ℝ) (hℓ : ℓ∈Icc (0:ℝ) (1/16)) := V0808GainRawCosts.W C H ht u hℓ Λ ζ E w (hMass ℓ hℓ) hW
  obtain ⟨hΩ,_,hAv,_⟩ := V0808GainSquareBills.actual C step ht u j ζ Λ ν hKL Ip W K mW mK hP (fun _ _=>rfl)
  constructor
  · refine le_trans ?_ hΩ
    apply lintegral_mono_ae
    filter_upwards [VisitCoefficientNativeOmegaTonelli.survival_support d step] with s hs
    exact (exact_cost C H Λ ζ E hE hI w hw k hk hs).le
  · refine le_trans ?_ hAv
    apply lintegral_mono_ae
    filter_upwards [VisitInitialLengthAvPrimitive.length_support d step] with s hs
    exact (exact_cost C H Λ ζ E hE hI w hw k hk (by simpa only [hi] using hs)).le

#assert_standard_axioms ColdStartV13.V0808GainChronologicalDisplacementPaid.exact_cost
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDisplacementPaid.both
end
end ColdStartV13.V0808GainChronologicalDisplacementPaid
