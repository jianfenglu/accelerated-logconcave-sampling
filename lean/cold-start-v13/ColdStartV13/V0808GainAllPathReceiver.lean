import ColdStartV13.V0808GainChronologicalIntegratedReceiver
import ColdStartV13.V0808GainChronologicalStarReduce
import ColdStartV13.V0808OriginalGainTimeBudget
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.V0808TimeOriginalPrefix
import ColdStartV13.V0808GainTimeSharedCoefficient
import ColdStartV13.StandardAxiomAudit

/-! The weighted chronological primitive closes the scalar all-path
hGain after the original length/angle and freshness bills. The full
star row is exactly the initial row at one half, for the very same
arbitrary reduction: no new leading read or stock maximum is used. -/
namespace ColdStartV13.V0808GainAllPathReceiver
open Set MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainChronologicalAngle (coefficient)
open V0808GainChronologicalCurvature (scalePath finite_curvature)
open V0808GainChronologicalReceiver (angleLaw angleProfile angleMean tailPrice angle_paid)
open V0808GainAvTail (bill)
open V0808GainTimeSharedCoefficient (QEnvelope)
open V0808MixedT4WeightedQ (canonical)
open V0808TimeOriginalPrefix (F C₀)
open V0808InitialHeldOldFisherCanonical (fisher)
open V0808OldPositionFisher (prior)
open V0106PrefixReceiver (Hist n theta M T maxExtended)
open V0106EndToEndReceiver (admissible)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open HeatTail (heatLaw)
open RandomLengthDisintegration (pastLengths pastKernel_eq_frozenPhase)
open VisitLengthDensity (law hi)
open VisitLengthOmega (omega)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def weightedProfile (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (r : Path C) (θ : ℝ) : ℝ :=
  ∫s,s*Kpath C Λ (scalePath C r θ) s ∂law d step

def weightedAngle (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (r : Path C) : ℝ :=
  coefficient C r*(∫θ,weightedProfile C step Λ r θ ∂angleLaw)

private theorem weightedProfile_le (C : Data d) (step : ℕ)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (r : Path C) (θ : ℝ) :
    0≤weightedProfile C step Λ r θ ∧ weightedProfile C step Λ r θ≤angleProfile C step Λ r θ := by
  let μ := law d step
  let k := Kpath C Λ (scalePath C r θ)
  obtain ⟨mK,iK⟩ := finite_curvature C Λ ν hKL (scalePath C r θ) μ
  have hK (s : ℝ) : 0≤k s := ENNReal.toReal_nonneg
  have hs := VisitPathLengthFTC.support d step
  have hs' : ∀ᵐ s ∂μ,0≤s ∧ s≤1 := hs.mono (fun s hs=>⟨hs.1,hs.2.trans (by norm_num [hi])⟩)
  have iS : Integrable (fun s=>s*k s) μ := by
    apply iK.mono' (measurable_id.mul mK).aestronglyMeasurable
    exact hs'.mono (fun s hs=>by
      change ‖s*k s‖≤k s
      rw [Real.norm_of_nonneg (mul_nonneg hs.1 (hK s))]
      exact mul_le_of_le_one_left (hK s) hs.2)
  exact ⟨integral_nonneg_of_ae (hs'.mono (fun s hs=>mul_nonneg hs.1 (hK s))),
    integral_mono_ae iS iK (hs'.mono (fun s hs=>mul_le_of_le_one_left (hK s) hs.2))⟩

private theorem weighted_paid (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) (r : Path C)
    (hKθ : Integrable (angleProfile C step Λ r) angleLaw)
    (hKθw : Integrable (weightedProfile C step Λ r) angleLaw) :
    |t₀ C r*weightedAngle C step Λ r|+|t₀ C r*coefficient C r*omega d step (Kpath C Λ r)|≤
      C.q^2*(C.maximum step Λ).toReal+tailPrice C*(bill C step Λ ν Ipos).toReal := by
  have Fθ (u : ℝ) := weightedProfile_le C step Λ ν hKL r u
  have h1 : (∫θ,weightedProfile C step Λ r θ ∂angleLaw)≤
      ∫θ,angleProfile C step Λ r θ ∂angleLaw :=
    integral_mono hKθw hKθ (fun θ=>(Fθ θ).2)
  have h0 : 0≤∫θ,weightedProfile C step Λ r θ ∂angleLaw :=
    integral_nonneg (fun θ=>(Fθ θ).1)
  have h0' : 0≤∫θ,angleProfile C step Λ r θ ∂angleLaw := h0.trans h1
  have hB : |t₀ C r*weightedAngle C step Λ r|≤|t₀ C r*angleMean C step Λ r| := by
    simp only [weightedAngle,angleMean,←mul_assoc,abs_mul,abs_of_nonneg h0,abs_of_nonneg h0']
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact (add_le_add hB le_rfl).trans (angle_paid C step Λ ν hKL Ipos hI r hKθ)

theorem weighted_row (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) (r : Path C) (C₀ η : ℝ)
    (pairing anchor E : ℝ→ℝ) (gainError fresh : ℝ)
    (hKθ : Integrable (angleProfile C step Λ r) angleLaw)
    (hKθw : Integrable (weightedProfile C step Λ r) angleLaw)
    (hC : Integrable pairing (law d step)) (hF : Integrable anchor (law d step)) :
    let τ := t₀ C r
    let δ := coefficient C r
    let T := (bill C step Λ ν Ipos).toReal
    let K := Kpath C Λ r
    ((τ+δ)*omega d step K=(∫s,pairing s ∂law d step)-pairing 0-omega d step E) →
    (∫s,pairing s-anchor s ∂law d step)=weightedAngle C step Λ r+gainError+fresh →
    |τ*gainError|+|τ*fresh|+|τ*omega d step E|+|τ*(pairing 0-C₀)|≤η*T →
    |τ^2*omega d step K-τ*(∫s,anchor s-C₀ ∂law d step)|≤
      C.q^2*sSup (range (fun j : Path C=>(t₀ C j)^2*omega d step (Kpath C Λ j)))+
        (η+tailPrice C)*T := by
  intro τ δ T K hΩ hAv hPaid
  have hAngle := weighted_paid C step Λ ν hKL Ipos hI r hKθ hKθw
  have hM := (V0808GainMaximumReadback.actual C step Λ
    (V0808GainTableMaximumFinite.fin C step Λ ν hKL)).2.2
  rw [hM,integral_sub hF (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [integral_sub hC hF] at hAv
  have hEq : τ^2*omega d step K-τ*((∫s,anchor s ∂law d step)-C₀)=
      (τ*weightedAngle C step Λ r-τ*δ*omega d step K)+
        (((τ*gainError+τ*fresh)-τ*omega d step E)-τ*(pairing 0-C₀)) := by
    have h := congrArg (fun z : ℝ=>τ*z) hΩ
    have h' := congrArg (fun z : ℝ=>τ*z) hAv
    linear_combination h+h'
  rw [hEq]
  have hErr :
      |((τ*gainError+τ*fresh)-τ*omega d step E)-τ*(pairing 0-C₀)| ≤ η*T := by
    calc
      _ ≤ |(τ*gainError+τ*fresh)-τ*omega d step E|+|τ*(pairing 0-C₀)| := abs_sub _ _
      _ ≤ (|τ*gainError+τ*fresh|+|τ*omega d step E|)+|τ*(pairing 0-C₀)| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|τ*gainError|+|τ*fresh|+|τ*omega d step E|)+|τ*(pairing 0-C₀)| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := hPaid
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans hAngle) hErr)).trans_eq (by ring)


/-- What the exact original FTC and the signed bills supply, without either
a derivative of the bracket mean or the final path inequality as an input.
The second identity uses the real sampled-length factor, not its bound. -/
def NativePrimitives (C : Data d) (hist : Hist) (step : ℕ) (r : Path C) (η : ℝ) : Prop :=
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let μ := law d (step+1)
  let D := canonical C (n C) hist step 0 0 0
  let τ := t₀ C r
  let δ := coefficient C r
  let K := Kpath C Λ r
  let B := T C hist (step+1)
  ∃ (pairing E : ℝ→ℝ) (gainError fresh : ℝ),
    Integrable pairing μ ∧ Integrable (F D τ) μ ∧
    Integrable (angleProfile C (step+1) Λ r) angleLaw ∧
    Integrable (weightedProfile C (step+1) Λ r) angleLaw ∧
    ((τ+δ)*omega d (step+1) K=(∫s,pairing s ∂μ)-pairing 0-omega d (step+1) E) ∧
    ((∫s,pairing s-F D τ s ∂μ)=weightedAngle C (step+1) Λ r+gainError+fresh) ∧
    |τ*gainError|+|τ*fresh|+|τ*omega d (step+1) E|+|τ*(pairing 0-C₀ D)|≤η*B

private theorem common_budget (C : Data d) (hist : Hist) (step : ℕ) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ν := heatLaw (prior C) 1
    let I := fisher C (n C) (theta C) hist step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ ∧
    I≠⊤ ∧ (C.maximum (step+1) Λ).toReal=M C hist (step+1) ∧
    (bill C (step+1) Λ ν I).toReal=T C hist (step+1) ∧ 0≤T C hist (step+1) := by
  intro Λ ν I
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hξ : 0<theta C := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤ :=
    V0808GainOldEntropy.actual C.frame (n C) hξ hist step (prior C)
  have hMax : maxExtended C hist (step+1)≠⊤ :=
    V0808GainTableMaximumFinite.fin C (step+1) Λ ν hKL
  have hOld : V0106PrefixReceiver.h C (step+1) (pastLengths (step+1) hist)≠⊤ := by
    unfold V0106PrefixReceiver.h KineticActualHistoryAveraging.sourcePhaseEntropy
    rw [pastKernel_eq_frozenPhase C.frame (n C) (theta C) (step+1) hist,
      ←V0808OriginalGainTimeBudget.target C]
    exact hKL
  have hT : (bill C step Λ ν I).toReal=T C hist (step+1) :=
    (V0808OriginalGainTimeBudget.actual C hist step hOld hMax).2
  have hIndex : bill C (step+1) Λ ν I=bill C step Λ ν I := by
    unfold bill
    rw [V0903QuantitativeClockIndex.maximum C (step+1) step Λ]
  exact ⟨hKL,ENNReal.ofReal_ne_top,rfl,(congrArg ENNReal.toReal hIndex).trans hT,V0808OriginalGainTimeBudget.stock_nonneg C hist _ hOld⟩

private theorem angle_cap (C : Data d) : C.q^2≤(1/4:ℝ) := by
  have hA90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨_,hq,hQ,_,_,_,_⟩ :=
    ComparisonTableBounds.scheduled_row_inputs hA90 C.k16 (s:=C.s) rfl C.cut
  change (Precision.q C.A C.k)^2≤(1/4:ℝ)
  nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr hQ),mul_nonneg (sub_nonneg.mpr hQ)
    (by linarith only [hq] : 0≤1/2+Precision.q C.A C.k)]

def gainAll (η : ∀ {d : ℕ}, Data d→ℝ) (C : Data d) := η C+tailPrice C

/-- Native hGain for all rows, including zero clock and arbitrary star
reduction, once the non-star exact paid primitives are supplied. -/
theorem actual (C : Data d) (hist : Hist) (step : ℕ) {η : ℝ} (hη : 0≤η)
    (paid : ∀r : Path C,r.row≠some none→t₀ C r≠0→NativePrimitives C hist step r η) :
    let D := canonical C (n C) hist step 0 0 0
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let μ := law d (step+1)
    ∀r : Path C,|(t₀ C r)^2*omega d (step+1) (Kpath C Λ r)-
      t₀ C r*(∫s,F D (t₀ C r) s-C₀ D ∂μ)|≤
      (1/4:ℝ)*M C hist (step+1)+(η+tailPrice C)*T C hist (step+1) := by
  intro D Λ μ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let ν := heatLaw (prior C) 1
  let I := fisher C (n C) (theta C) hist step
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  obtain ⟨hKL,hI,hM,hB,hT⟩ := common_budget C hist step
  have hM₀ : 0≤M C hist (step+1) := ENNReal.toReal_nonneg
  have hTail : 0≤tailPrice C := mul_nonneg ENNReal.toReal_nonneg C.pars.1.le
  let R := fun (τ : ℝ) (K : ℝ→ℝ)=>
    |τ^2*omega d (step+1) K-τ*(∫s,F D τ s-C₀ D ∂μ)|≤
      (1/4:ℝ)*M C hist (step+1)+(η+tailPrice C)*T C hist (step+1)
  have hNonStar (r : Path C) (hr : r.row≠some none) : R (t₀ C r) (Kpath C Λ r) := by
    by_cases hzero : t₀ C r=0
    · simpa only [R,hzero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero,abs_zero] using
        add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1/4) hM₀) (mul_nonneg (add_nonneg hη hTail) hT)
    obtain ⟨J,E,e,f,iJ,iF,iθ,iθw,hΩ,hAv,hPay⟩ := paid r hr hzero
    have hPay' : |t₀ C r*e|+|t₀ C r*f|+|t₀ C r*omega d (step+1) E|+
        |t₀ C r*(J 0-C₀ D)|≤η*(bill C (step+1) Λ ν I).toReal := by
      rw [hB]
      exact hPay
    have hh := weighted_row C (step+1) Λ ν hKL I hI r (C₀ D) η J (F D (t₀ C r))
      E e f iθ iθw iJ iF hΩ hAv hPay'
    have hMaxFin : C.maximum (step+1) Λ≠⊤ :=
      V0808GainTableMaximumFinite.fin C (step+1) Λ ν hKL
    rw [(V0808GainMaximumReadback.actual C (step+1) Λ hMaxFin).2.2,hM,hB] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (angle_cap C) hM₀) le_rfl)
  intro r
  by_cases hr : r.row=some none
  · exact V0808GainChronologicalStarReduce.transfer C Λ R r hr
      (fun p hp=>hNonStar p (by rw [hp]; exact Ne.symm (Option.some_ne_none _)))
  · exact hNonStar r hr

theorem envelope (η : ∀ {d : ℕ},Data d→ℝ) (hη : QEnvelope η admissible) :
    QEnvelope (fun C=>gainAll η C) admissible := by
  obtain ⟨N,m,B,hB,hη⟩ := hη
  let D := (1/16:ℝ)*5529600*Real.exp 1
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨N,m,B+D,add_nonneg hB hD,?_⟩
  intro d C hA hAdm
  have hQ : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
  have hs : Real.sqrt C.a≤1 := Real.sqrt_le_one.mpr C.pars.2.1
  have ha : C.a≤Real.sqrt C.a := by
    nlinarith only [Real.sq_sqrt C.pars.1.le,mul_nonneg (Real.sqrt_nonneg C.a) (sub_nonneg.mpr hs)]
  have hTail : tailPrice C≤D*(C.q⁻¹)^m*Real.sqrt C.a := by
    have he : tailPrice C=D*C.a := by
      unfold tailPrice V0808GainTailNumerics.coeff
      change (ENNReal.ofReal D).toReal*C.a=D*C.a
      rw [ENNReal.toReal_ofReal hD]
    rw [he]
    calc
      _ ≤ D*Real.sqrt C.a := mul_le_mul_of_nonneg_left ha hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hQ) hD)
        (Real.sqrt_nonneg _)
  unfold gainAll
  exact (add_le_add (hη C hA hAdm) hTail).trans_eq (by ring)

end
end ColdStartV13.V0808GainAllPathReceiver
#assert_standard_axioms ColdStartV13.V0808GainAllPathReceiver.actual
#assert_standard_axioms ColdStartV13.V0808GainAllPathReceiver.envelope
#print axioms ColdStartV13.V0808GainAllPathReceiver.actual
