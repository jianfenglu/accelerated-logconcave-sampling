import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedPaid
import ColdStartV13.V0808GainChronologicalDirectAbsolute
import ColdStartV13.V0808GainJoinClocked
import ColdStartV13.V0903QuantitativeClockIndex

/-! The two *proved* clocked summands of original chronological gain:
on the exact same chosen chart and actual product measures. No
quantitative premise is needed from the downstream gain receiver. -/
namespace ColdStartV13.V0808GainChronologicalPaidError
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitCoefficientSplitArray (keep)
open VisitCoefficientWeightedTable (weighted)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitActualPathHessianPrice (pathRead pathRadius)
open VisitSparePhysical (precisionGain)
open VisitPrecisionAverage (endPoint)
open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)
open VisitTerminalCharts (clip clip_eq clip_meas)
open VisitLengthDensity (law)
open VisitLengthEnds (cutoffConstant)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainMaximumReadback (Path t₀)
open V0808GainAllChartBook (height Material)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808GainChronologicalJointPaid (Ωcoeff Avcoeff)
open V0808GainAvTail (bill)
open V0808GainIntegratedSignedOuter (WindowData)
open V0808GainStarChargeScalars (terminal)
open V0808PaidGainHessian (prior)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open OuterTableColumns (bracketMeasure)
open V0808GainChronologicalWindowData (mixed)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "T" => ℝ×ℝ
local notation "N" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)

open V0808GainChronologicalDirectAbsolute (direct)

/-- Both tariffs are unchanged, including the mixed pairing factor 10/9. -/
def cost (K : ℕ) (C : Data d) : ℝ :=
  V0808GainChronologicalMixedPaid.coeff K C+
    ((V0808GainSquareBills.P C).toReal+(V0808GainSquareBills.A C).toReal)

theorem step_law (d i j : ℕ) : law d i=law d j :=
  (V0903QuantitativeScalarLength.actual d i).trans
    (V0903QuantitativeScalarLength.actual d j).symm

theorem step_survival (d i j : ℕ) : survivalMeasure d i=survivalMeasure d j :=
  V0903QuantitativeClockIndex.weight d i j

theorem paid :
    ∃ K Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (ζ : Reduction C.p C.H)
    (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ), (∀i,Measurable (fun s=>u s i)) →
    (∀s∈Icc (0:ℝ) (1/16),∑i,(testedVector C (u s) i)^2≤4) →
    0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) →
    ∀ (E : State d (M C.p (C.H-1)) ≃ State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ), Material C p.start p.clock p.row E c →
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → (∀y,(E y).1=y.1) →
    (∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y) →
    (∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z) →
    c (Fin.last (N C))=0 →
    (pathRadius (C.w p.start p.clock p.row).d)^2=1-∑i,(c i)^2 →
    let ρ := pathRadius (C.w p.start p.clock p.row).d
    ∀ hr : 0<ρ, ρ≤1 →
    (∀x y,(E (take (height C) (x,y))).1+(lift (d:=d) c).adjoint (E (take (height C) (x,y))).2=
      pathRead x (C.w p.start p.clock p.row).d (C.obs p.start p.clock p.row x) (keep y)) →
    (∀ (x z : Space d) (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p (C.H-1))→ℝ),
      (∑i,(b i)^2)≤4 →
      ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted p.start (fun i=>ENNReal.ofReal
            (VisitCoefficientRetainedRows.row C p.start p.clock x i y z))) →
    ∀ (μ : Measure ℝ) [SFinite μ],μ univ≤1 →
    (μ=survivalMeasure d (step+1) ∨ μ=law d (step+1)) →
    let h := C.H-1
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (V0808OldPositionFisher.potential C)
        (step+1) (pastLengths (step+1) history))
    let Q := mixed C p history step ζ u E c
    let D := direct C p history step ζ u E c hr
    let B := (bill C step Λ ν I).toReal
    let Mpair := μ.prod (bracketMeasure C.L)
    Integrable Q Mpair ∧ Integrable D Mpair ∧
      (∫z,|Q z| ∂Mpair)+(∫z,|D z| ∂Mpair)≤cost K C*√C.a*B := by
  obtain ⟨K,Amin,hMixed⟩ := V0808GainChronologicalMixedPaid.actual
  refine ⟨K,Amin,?_⟩
  intro d C hA p hNotStar history step ν _ ζ u mu hu hd hdL E c hMat hE hI hX hSp hShift hc
    hRad r hr hr₁ hCtr hDis μ _ hMass hLaw h ξ Λ hKL I Q D B Mpair
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  have hLaw' : μ=survivalMeasure d step ∨ μ=law d step := by
    rcases hLaw with hΩ|hAv
    · exact Or.inl (hΩ.trans (step_survival d (step+1) step))
    · exact Or.inr (hAv.trans (step_law d (step+1) step))
  obtain ⟨iQ,hQ,_,_⟩ := hMixed C hA p hNotStar history step ν ζ u mu hu hd hdL E c hMat
    hE hI hX hSp hShift hc hr hr₁ hCtr hDis μ hMass hLaw' hKL
  obtain ⟨iD,hD⟩ := V0808GainChronologicalDirectAbsolute.actual C p history step ν ζ u mu hu E c
    hE hI hX hSp hShift hc hRad hr hr₁ hCtr hDis μ hLaw' hKL
  refine ⟨iQ,iD,(add_le_add hQ hD).trans_eq ?_⟩
  unfold cost B
  ring

/-- Same signed error as used by the original length and angular FTC.
The only further input is the exact rate identity, not a new bound. -/
theorem join (μ ρ : Measure ℝ) [SFinite μ] [SFinite ρ]
    {τ A : ℝ} (hτ : 0<τ) (R K Q D : T→ℝ)
    (iK : Integrable K (μ.prod ρ))
    (hPaid : Integrable Q (μ.prod ρ) ∧ Integrable D (μ.prod ρ) ∧
      (∫z,|Q z| ∂μ.prod ρ)+(∫z,|D z| ∂μ.prod ρ)≤A)
    (hExact : ∀ᵐ z ∂μ.prod ρ,τ*(R z-K z)=Q z+D z) :
    let E := fun s=>∫p,τ⁻¹*(Q (s,p)+D (s,p)) ∂ρ
    Integrable R (μ.prod ρ) ∧ Integrable E μ ∧
      (∀ᵐ s ∂μ,(∫p,R (s,p) ∂ρ)=(∫p,K (s,p) ∂ρ)+E s) ∧
      τ*(∫s,|E s| ∂μ)≤A ∧ τ*(∫z,|R z-K z| ∂μ.prod ρ)≤A := by
  intro E
  obtain ⟨iR,iE,hSplit,hE,hAbs⟩ := V0808GainJoinClocked.actual μ ρ hτ R K Q D iK hPaid.1 hPaid.2.1 hExact
  exact ⟨iR,iE,hSplit,hE.trans hPaid.2.2,hAbs.trans hPaid.2.2⟩

theorem omega_eq_integral (d j : ℕ) (f : ℝ→ℝ) :
    VisitLengthOmega.omega d j f=∫s,f s ∂survivalMeasure d j := by
  unfold survivalMeasure VisitLengthOmega.omega
  rw [integral_withDensity_eq_integral_toReal_smul
    (VisitLengthOmega.timeWeight_measurable d j).ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  congr 1
  funext s
  rw [smul_eq_mul,ENNReal.toReal_ofReal (VisitLengthOmega.timeWeight_nonneg d j s)]

/-- Two genuinely paid lengths enter the one error budget. The absolute
price is computed separately before either signed averaging step. -/
theorem both {τ P : ℝ} (hτ : 0<τ) (d j : ℕ) (Eₗ Eₐ : ℝ→ℝ)
    (hₗ : τ*(∫s,|Eₗ s| ∂survivalMeasure d j)≤P)
    (hₐ : τ*(∫s,|Eₐ s| ∂law d j)≤P) :
    |τ*(∫s,Eₐ s ∂law d j)|+|τ*VisitLengthOmega.omega d j Eₗ|≤2*P := by
  simp only [omega_eq_integral,abs_mul,abs_of_nonneg hτ.le,two_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hτ.le).trans hₐ)
    ((mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hτ.le).trans hₗ)

end
end ColdStartV13.V0808GainChronologicalPaidError
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPaidError.paid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPaidError.join
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPaidError.both
