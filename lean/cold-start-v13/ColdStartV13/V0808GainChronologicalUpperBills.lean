import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalHighScoreBorel
import ColdStartV13.V0808GainChronologicalSelectedStatic
import ColdStartV13.V0808GainChronologicalTrueJointPaid
import ColdStartV13.V0808GainChronologicalDefectPaid
import ColdStartV13.V0808GainStarChargeScalars

/-! Read the chronology's charged upper square by its four original
observed profiles. The static table enters only with the same clock τ².
The two different length laws keep their own static caps. -/
namespace ColdStartV13.V0808GainChronologicalUpperBills
open Set Filter MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackFullSourceLaw (rawLog)
open VisitStackOriginalWeightedScore (dx)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitSparePhysical (precisionGain)
open VisitActualMatrixAdjoint (std)
open VisitGramGeometry (hsSq)
open VisitTerminalCharts (clip clip_eq clip_mem)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open OuterTableColumns (bracketMeasure)
open VisitLengthDensity (law hi)
open V0808GainStockScoreChronological (Admissible)
open V0808PaidGainHessian (prior root)
open V0808GainNativeWindowB2Charge (fixedArray)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainB2IntegratedGeometry (compact_spare spare)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h
local notation "T" => ℝ×ℝ

def position (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (E : S C≃S C) (D : A C→L[ℝ]X) (r : ℝ)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) : ℝ≥0∞ :=
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let L := fun y=>Real.log (obs E (raw (k p) b) y/ref (prior C) r D y)
  ∫⁻y,ENNReal.ofReal (‖dx (fderiv ℝ L y)‖^2) ∂observed Λ ζ s p H E

theorem borel (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (u : ℝ→Fin (Total C.p (h+1))→ℝ)
    (mu : ∀i,Measurable (fun s=>u s i))
    (E : S C≃S C) (D : A C→L[ℝ]X) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k) (τ : ℝ) :
    let s' := fun q : T=>clip (1/16) q.1
    let p' := fun q : T=>max 10 q.2
    let F := fun q=>V0808GainChronologicalDefectPaid.profile C H Λ ζ E D (r^2) k (s' q) (p' q)
    let Y := fun q=>position C H Λ ζ E D (r^2) k (s' q) (p' q)
    let R := fun q=>ENNReal.ofReal (τ^2)*
      V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k (s' q) (p' q)
    let W := fun q=>∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ u k τ (s' q) (p' q) y
      ∂observed Λ ζ (s' q) (p' q) H E
    Measurable F ∧ Measurable Y ∧ Measurable R ∧ Measurable W := by
  intro s' p' F Y R W
  let j := Fin.last (N C)
  let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
  let b := fun q : T=>column (height:=h) ζ₀ (s' q) (p' q)
  let L := fun q : T=>fun y : S C=>Real.log (obs E (raw (k (p' q)) (b q)) y/ref (prior C) (r^2) D y)
  let L₀ := fun q : T=>rawLog (prior C) (raw (k (p' q)) (b q))
  let U := fun q : T×S C=> (precisionGain (p' q.1)*b q.1 j) • observedMark (k (p' q.1)) (p' q.1) (b q.1) E q.2
  let F₀ := fun q : T×S C=>‖dx (fderiv ℝ (L q.1) q.2-fderiv ℝ (L₀ q.1) (E.symm q.2))‖^2
  let Y₀ := fun q : T×S C=>‖dx (fderiv ℝ (L q.1) q.2)‖^2
  let R₀ := fun q : T×S C=>‖root C r hr (q.2.1+D q.2.2) (U q)‖^2
  let W₀ := fun q : T×S C=>hsSq (std (I:=Fin d))
    (fderiv ℝ (fun x=>fixedMultiplier E (radial (h:=h) C).toContinuousLinearMap
      (fixedArray j q.2) (testedVector C (u (s' q.1))) x (U q)) q.2.1)
  have ms : Measurable s' := (VisitTerminalCharts.clip_meas _).comp measurable_fst
  obtain ⟨mF,mY,mR,mW⟩ : Measurable F₀ ∧ Measurable Y₀ ∧ Measurable R₀ ∧ Measurable W₀ :=
    V0808GainChronologicalHighScoreBorel.actual C H Λ ζ Prod.fst Prod.snd
      measurable_fst measurable_snd (u ∘ s') (fun i=>(mu i).comp ms) hr hr₁ D E hE hI k mk hk
  let ρ := fun q : T=>observed Λ ζ (s' q) (p' q) H E
  have mObs (V : T×S C→ℝ≥0∞) (mV : Measurable V) :
      Measurable (fun q=>∫⁻y,V (q,y) ∂ρ q) :=
    (V0808GainChronologicalObservedBorel.actual C H Λ ζ Prod.fst Prod.snd
      measurable_fst measurable_snd E hE hI k mk hk (fun _=>0) measurable_const V mV).2
  have hSp (q : T) : precisionGain (p' q)*b q j=spare C ζ (s' q) (p' q) :=
    compact_spare C.p1 ζ H (clip_mem (by norm_num) _) (le_max_left _ _)
  refine ⟨mObs _ mF.ennreal_ofReal,mObs _ mY.ennreal_ofReal,?_,?_⟩
  · have hRead (q : T) : R q=ENNReal.ofReal (τ^2)*(∫⁻y,ENNReal.ofReal (R₀ (q,y)) ∂ρ q) := by
      unfold R
      congr 1
      unfold V0808GainChronologicalSelectedStatic.profile
      apply lintegral_congr
      intro y
      have hEq : U (q,y)=spare C ζ (s' q) (p' q) • observedMark (k (p' q)) (p' q) (b q) E y := by
        dsimp only [U]
        rw [hSp]
      exact congrArg (fun z : X=>ENNReal.ofReal (‖root C r hr (y.1+D y.2) z‖^2)) hEq.symm
    rw [funext hRead]
    exact measurable_const.mul (mObs _ mR.ennreal_ofReal)
  · have hRead (q : T) : W q=∫⁻y,ENNReal.ofReal (τ^2*W₀ (q,y)) ∂ρ q := by
      apply lintegral_congr
      intro y
      have hEq : U (q,y)=spare C ζ (s' q) (p' q) • observedMark (k (p' q)) (p' q) (b q) E y := by
        dsimp only [U]
        rw [hSp]
      exact congrArg (fun z : X=>ENNReal.ofReal (τ^2*hsSq (std (I:=Fin d))
        (fderiv ℝ (fun x=>fixedMultiplier E (radial (h:=h) C).toContinuousLinearMap
          (fixedArray j y) (testedVector C (u (s' q))) x z) y.1))) hEq.symm
    rw [funext hRead]
    exact mObs _ (measurable_const.mul mW).ennreal_ofReal

/-- The original Book position defect is a positive subterm of the
paired charged defect/lag integral, on precisely the same native law. -/
theorem defect (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (E : S C≃S C) (D : A C→L[ℝ]X) (r : ℝ)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) :
    V0808GainChronologicalDefectPaid.profile C H Λ ζ E D r k s p≤
      V0808GainChronologicalTrueJointPaid.profile C H Λ ζ E D r k s p :=
  lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))

/-- Integrate the genuine high-score majorant on either original
length law, charging each term at its own original tariff. This
form is useful both for Ω's exact M and the cutoff*M term in Av. -/
theorem regular (C : Data d) (μ : Measure ℝ) (hμ : μ univ≤1)
    (D R W : T→ℝ≥0∞) (I PD PR PW : ℝ≥0∞)
    (mD : Measurable D) (mR : Measurable R) (mW : Measurable W)
    (hD : (∫⁻s,∫⁻p,D (s,p) ∂bracketMeasure C.L ∂μ)≤PD)
    (hR : (∫⁻s,∫⁻p,R (s,p) ∂bracketMeasure C.L ∂μ)≤PR)
    (hW : (∫⁻s,∫⁻p,W (s,p) ∂bracketMeasure C.L ∂μ)≤PW) :
    let G := fun q=>4*(I+D q)+2*R q+W q
    Measurable G ∧ (∫⁻s,∫⁻p,G (s,p) ∂bracketMeasure C.L ∂μ)≤4*(I+PD)+2*PR+PW := by
  intro G
  have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
  let ρ := bracketMeasure C.L
  let : IsProbabilityMeasure ρ := VisitMixedBracketTail.bracket_probability hL
  exact ⟨((measurable_const.mul (measurable_const.add mD)).add
    (measurable_const.mul mR)).add mW,
    V0808GainStarChargeScalars.regular_upper μ ρ hμ (by rw [measure_univ])
      G D R W I PD PR PW mD mR mW (ae_of_all _ (fun _=>ae_of_all _ (fun _=>le_rfl))) hD hR hW⟩

end
end ColdStartV13.V0808GainChronologicalUpperBills
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUpperBills.borel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUpperBills.defect
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUpperBills.regular
