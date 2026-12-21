import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalUpperBills
import ColdStartV13.V0808GainChronologicalJointPaid
import ColdStartV13.V0808GainAllRowB2Prices

/-! The complete *normal bracket* upper square on the original clocked
chronological high window. No new numeric estimates are premises:
all three independent profiles are paid by the selected native Book,
the genuine scheduled curvature table, and the held B2 theorem. -/
namespace ColdStartV13.V0808GainChronologicalUpperScheduled
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitActualPathHessianPrice (pathRead pathRadius)
open VisitCoefficientSplitArray (keep)
open VisitLengthDensity (law hi)
open VisitLengthEnds (cutoffConstant)
open VisitTerminalCharts (clip clip_eq)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open V0808GainMaximumReadback (Path t₀)
open V0808GainAllChartBook (height Material)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainChronologicalJointPaid (Ωcoeff Avcoeff)
open V0808GainAvTail (bill)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open OuterTableColumns (bracketMeasure)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {d : ℕ}
local notation "X" => Space d
local notation "T" => ℝ×ℝ
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "N" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)

theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (step : ℕ) {ξ : ℝ},0<ξ→∀ (history : ℕ→ℝ×ℝ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (ζ : Reduction C.p C.H)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → Material C p.start p.clock p.row E c →
    (∀y,(E y).1=y.1) →
    (∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z) →
    let r := pathRadius (C.w p.start p.clock p.row).d
    let D := (lift (d:=d) c).adjoint
    ∀ (hr : 0<r),r≤1 →
    (∀ x y,(E (take (height C) (x,y))).1+D (E (take (height C) (x,y))).2=
      pathRead x (C.w p.start p.clock p.row).d (C.obs p.start p.clock p.row x) (keep y)) →
    ∀ (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ), (∀i,Measurable (fun s=>u s i)) →
    (∀s∈Icc (0:ℝ) (1/16),∑i,(V0808GainChronologicalSideFrames.testedVector C (u s) i)^2≤4) →
    let H := height C
    let h := C.H-1
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let k := oldLikelihood C h ξ history step
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let τ := t₀ C p
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (V0808OldPositionFisher.potential C)
      (step+1) (pastLengths (step+1) history))
    let B := bill C step Λ ν I
    let s' := fun q : T=>clip (1/16) q.1
    let p' := fun q : T=>max 10 q.2
    let Δ := fun q=>V0808GainChronologicalDefectPaid.profile C H Λ ζ E D (r^2) k (s' q) (p' q)
    let R := fun q=>ENNReal.ofReal (τ^2)*
      V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k (s' q) (p' q)
    let W := fun q=>∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ u k τ (s' q) (p' q) y
      ∂observed Λ ζ (s' q) (p' q) H E
    let G := fun q=>4*(I+Δ q)+2*R q+W q
    Measurable Δ ∧ Measurable R ∧ Measurable W ∧ Measurable G ∧
    (∫⁻s,∫⁻v,G (s,v) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      4*(I+Ωcoeff C*ENNReal.ofReal C.a*B)+2*C.maximum step Λ+
        V0808GainSquareBills.P C*ENNReal.ofReal C.a*B ∧
    (∫⁻s,∫⁻v,G (s,v) ∂bracketMeasure C.L ∂law d step)≤
      4*(I+Avcoeff C*ENNReal.ofReal C.a*B)+
      2*ENNReal.ofReal (cutoffConstant C.L*(C.maximum step Λ).toReal+
        (V0808GainTailNumerics.coeff C).toReal*C.a*B.toReal)+
        V0808GainSquareBills.A C*ENNReal.ofReal C.a*B := by
  obtain ⟨Amin,hJoint⟩ := V0808GainChronologicalJointPaid.actual
  refine ⟨Amin,?_⟩
  intro d C hA p hStar step ξ hξ history ν _ ζ E c hE hI hMat hX hShift
    r D hr hr₁ hCtr u mu hu H h Λ k hKL τ I B s' p' Δ R W G
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  obtain ⟨mD,_,mR,mW⟩ := V0808GainChronologicalUpperBills.borel C H Λ ζ u mu E D hE hI hr hr₁ k mk hk τ
  have hT : τ∈Icc (0:ℝ) (1/2) := V0808GainSquareBills.τ_mem C p.start.property p.row
  have hτ : τ^2≤1 := (pow_le_pow_left₀ hT.1 hT.2 2).trans (by norm_num)
  have hB : V0808GainB2Pointwise.Certificate C (height C) E :=
    V0808GainAllRowB2Prices.certificate C p.start p.clock p.row E c hMat hX
  obtain ⟨hBΩ,hBAv⟩ := V0808GainChronologicalLengthB2.both C H E hE hI hX hB hShift
    h hξ history step p.start.property hτ p.clock ν I ζ u hu hKL
  obtain ⟨_,hRΩ,hRAv⟩ := V0808GainChronologicalSelectedStatic.actual C p ζ step h hξ history
    ν I ENNReal.ofReal_ne_top E D hE.continuous hI.continuous hr hr₁ rfl hCtr hKL
  obtain ⟨hDΩ,hDAv⟩ := hJoint C hA p hStar step Λ ν hKL I ζ E c hE hI hMat k hk
  let J := V0808GainChronologicalTrueJointPaid.profile C H Λ ζ E D (r^2) k
  have hClip (μ : Measure ℝ) (F : ℝ→ℝ→ℝ≥0∞)
      (hs : ∀ᵐs ∂μ,s∈Icc (0:ℝ) (1/16)) :
      (∫⁻ s,∫⁻ v,F (clip (1/16) s) (max 10 v) ∂bracketMeasure C.L ∂μ)=
        ∫⁻s,∫⁻v,F s (max 10 v) ∂bracketMeasure C.L ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hs] with s hs
    rw [clip_eq hs]
  have hDef (μ : Measure ℝ) (hs : ∀ᵐs ∂μ,s∈Icc (0:ℝ) (1/16)) :
      (∫⁻s,∫⁻v,Δ (s,v) ∂bracketMeasure C.L ∂μ)≤
        ∫⁻s,∫⁻v,J s (max 10 v) ∂bracketMeasure C.L ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hs] with s hs
    apply lintegral_mono
    intro v
    change V0808GainChronologicalDefectPaid.profile C H Λ ζ E D (r^2) k
      (clip (1/16) s) (max 10 v)≤_
    rw [clip_eq hs]
    exact V0808GainChronologicalUpperBills.defect C H Λ ζ E D (r^2) k s (max 10 v)
  have hRad (μ : Measure ℝ) (hs : ∀ᵐs ∂μ,s∈Icc (0:ℝ) (1/16)) :
      (∫⁻s,∫⁻v,R (s,v) ∂bracketMeasure C.L ∂μ)=
        ∫⁻s,ENNReal.ofReal (τ^2)*(∫⁻v,V0808GainChronologicalSelectedStatic.profile
          C H Λ ζ E D r hr k s (max 10 v) ∂bracketMeasure C.L) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hs] with s hs
    dsimp only [R,s',p']
    rw [clip_eq hs,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let W' := fun s v=>∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ u k τ s v y ∂observed Λ ζ s v H E
  have hSΩ : ∀ᵐs ∂survivalMeasure d step,s∈Icc (0:ℝ) (1/16) :=
    VisitCoefficientNativeOmegaTonelli.survival_support d step
  have hSAv : ∀ᵐs ∂law d step,s∈Icc (0:ℝ) (1/16) := VisitPathLengthFTC.support d step
  have hΩ := V0808GainChronologicalUpperBills.regular C (survivalMeasure d step)
    (survivalMeasure_mass_le_one d step) Δ R W I _ _ _ mD mR mW
    ((hDef _ hSΩ).trans hDΩ) ((hRad _ hSΩ).trans_le hRΩ) ((hClip _ W' hSΩ).trans_le hBΩ)
  have hAv := V0808GainChronologicalUpperBills.regular C (law d step)
    (by rw [measure_univ]) Δ R W I _ _ _ mD mR mW
    ((hDef _ hSAv).trans hDAv) ((hRad _ hSAv).trans_le hRAv) ((hClip _ W' hSAv).trans_le hBAv)
  exact ⟨mD,mR,mW,hΩ.1,hΩ.2,hAv.2⟩

end
end ColdStartV13.V0808GainChronologicalUpperScheduled
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUpperScheduled.actual
