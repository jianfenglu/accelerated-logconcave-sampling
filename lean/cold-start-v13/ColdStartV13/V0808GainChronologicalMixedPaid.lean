import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMeasureContract
import ColdStartV13.V0808GainChronologicalWindowData
import ColdStartV13.V0808GainChronologicalNativeWindow
import ColdStartV13.V0808GainChronologicalSignedProfile
import ColdStartV13.V0808GainChronologicalTerminalUpper
import ColdStartV13.V0808GainChronologicalBookFrame
import ColdStartV13.V0808GainChronologicalMarkScheduled
import ColdStartV13.V0808GainChronologicalUpperScheduled

/-! Original chronological mixed derivative cost on either actual
length measure. This is the clocked, signed, pre-precision rate, with
absolute product L¹ and post-precision signed mean control. -/
namespace ColdStartV13.V0808GainChronologicalMixedPaid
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
open V0808GainChronologicalMeasureContract (epsilon_eq)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "T" => ℝ×ℝ
local notation "N" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)

def PF (C : Data d) : ℝ≥0∞ :=
  9*(V0808GainSquareBills.P C+Ωcoeff C+V0808GainSquareBills.A C+Avcoeff C)
def PG (C : Data d) : ℝ≥0∞ :=
  4*(1+Ωcoeff C+Avcoeff C)+2*(1+ENNReal.ofReal (cutoffConstant C.L)+V0808GainTailNumerics.coeff C)+
    V0808GainSquareBills.P C+V0808GainSquareBills.A C+1

private theorem payment_finite (C : Data d) : PF C≠⊤ ∧ PG C≠⊤ := by
  simp only [PF,PG,Ωcoeff,Avcoeff,V0808GainChronologicalJointPaid.trueΩ,V0808GainChronologicalJointPaid.trueAv,
    V0808GainBookTrueAverage.qPrice,V0808GainBookPhysicalPairedSignedNativeOmegaAv.Ωcharge,
    V0808GainBookPhysicalPairedSignedNativeOmegaAv.Avcharge,V0808GainBookPhysicalPairedSignedNativeOmegaAv.charge₀,
    V0808GainBookPhysicalPairedSignedNativeOmegaAv.charge₁,V0808GainSquareBills.P,V0808GainSquareBills.A,
    VisitTerminalAllMarkOmega.charge,Data.pricePolynomial,V0808GainTailNumerics.coeff]
  repeat' first
    | exact ENNReal.ofReal_ne_top
    | exact ENNReal.one_ne_top
    | exact ENNReal.ofNat_ne_top
    | apply ENNReal.add_ne_top.mpr
    | apply ENNReal.mul_ne_top
    | constructor

def coeff (K : ℕ) (C : Data d) : ℝ :=
  ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*Real.exp 3*√((PF C).toReal+1)*√((PG C).toReal+1)

theorem actual :
    ∃ K Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (ζ : Reduction C.p C.H)
    (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ), (∀i,Measurable (fun s=>u s i)) →
    (∀s∈Icc (0:ℝ) (1/16),∑i,(testedVector C (u s) i)^2≤4) →
    0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) →
    ∀ (E : (State d (M C.p (C.H-1)))≃(State d (M C.p (C.H-1)))) (c : Fin (M C.p (C.H-1))→ℝ), Material C p.start p.clock p.row E c →
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → (∀y,(E y).1=y.1) →
    (∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y) →
    (∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z) →
    c (Fin.last (N C))=0 →
    let ρ := pathRadius (C.w p.start p.clock p.row).d
    0<ρ → ρ≤1 →
    (∀x y,(E (take (height C) (x,y))).1+(lift (d:=d) c).adjoint (E (take (height C) (x,y))).2=
      pathRead x (C.w p.start p.clock p.row).d (C.obs p.start p.clock p.row x) (keep y)) →
    (∀ (x z : (Space d)) (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p (C.H-1))→ℝ),
      (∑i,(b i)^2)≤4 →
      ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted p.start (fun i=>ENNReal.ofReal
            (VisitCoefficientRetainedRows.row C p.start p.clock x i y z))) →
    ∀ (μ : Measure ℝ) [SFinite μ],μ univ≤1 →
    (μ=survivalMeasure d step ∨ μ=law d step) →
    let h := C.H-1
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (V0808OldPositionFisher.potential C)
        (step+1) (pastLengths (step+1) history))
    let _J := Data.excess Λ ν
    let T₀ := bill C step Λ ν I
    let _ε := (2:ℝ)^(-4*(C.L:ℝ))
    let _Cw := (10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ)
    let Φ := mixed C p history step ζ u E c
    let ρ₀ := bracketMeasure C.L
    Integrable Φ (μ.prod ρ₀) ∧
    (∫q,|Φ q| ∂μ.prod ρ₀)≤coeff K C*√C.a*T₀.toReal ∧
    Integrable (fun s=>∫v,Φ (s,v) ∂ρ₀) μ ∧
    (∫s,|∫v,Φ (s,v) ∂ρ₀| ∂μ)≤coeff K C*√C.a*T₀.toReal := by
  obtain ⟨K,Amin,hData⟩ := V0808GainChronologicalWindowData.actual
  refine ⟨K,Amin,?_⟩
  intro d C hA p hStar history step ν _ ζ u mu hu hd hdL E c hMat hE hI hX hSp hShift hc
    r hr hr₁ hCtr hDis μ _ hμ hμLaw h ξ Λ hKL I J T₀ ε Cw Φ ρ₀
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let M := C.maximum step Λ
  let E₀ := Precision.ε₀ C.A C.k
  let B₀ := ENNReal.ofReal (C.q⁻¹^660)*(1+I+J)
  obtain ⟨F,G,mΦ,mF,mG,hWindow,hFΩ,hFAv,hGΩ,hGAv⟩ :=
    hData C hA p hStar history step ν ζ u mu hu hd hdL E c hMat hE hI hX hSp hShift hc
      hr hr₁ hCtr hDis hKL
  have hM : M≠⊤ := V0808GainTableMaximumFinite.fin C step Λ ν hKL
  have hI₀ : I≠⊤ := ENNReal.ofReal_ne_top
  have hJ : J≠⊤ := ENNReal.ofReal_ne_top
  have hf₀ : M+I≠⊤ := ENNReal.add_ne_top.mpr ⟨hM,hI₀⟩
  have hf₁ : ENNReal.ofReal ξ*J≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ
  have hf₂ : M+I+ENNReal.ofReal ξ*J≠⊤ := ENNReal.add_ne_top.mpr ⟨hf₀,hf₁⟩
  have hf₃ : ENNReal.ofReal E₀^2≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hT : T₀≠⊤ := ENNReal.add_ne_top.mpr ⟨hf₂,hf₃⟩
  have hξ₀ : 0≤ξ := by unfold ξ Precision.ξ;positivity
  have hE₀ : 0≤E₀ := (Precision.ε₀_pos (by have := C.k16;omega)).le
  have htReal : T₀.toReal=M.toReal+I.toReal+ξ*J.toReal+E₀^2 := by
    change (M+I+ENNReal.ofReal ξ*J+ENNReal.ofReal E₀^2).toReal=_
    rw [ENNReal.toReal_add hf₂ hf₃,ENNReal.toReal_add hf₀ hf₁,ENNReal.toReal_add hM hI₀,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hξ₀,ENNReal.toReal_ofReal hE₀]
  have hTM : M≤T₀ := (self_le_add_right _ _).trans ((self_le_add_right _ _).trans (self_le_add_right _ _))
  have hTI : I≤T₀ := (self_le_add_left _ _).trans ((self_le_add_right _ _).trans (self_le_add_right _ _))
  have hE₁ : E₀≤1 := by
    have hDy := Precision.ε₀_dyadic (A:=C.A) (K:=C.k) (s:=C.s) C.k16 rfl
    change E₀=(((2:ℝ)^C.L)⁻¹) at hDy
    rw [hDy]
    exact (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hTε : ENNReal.ofReal ε≤T₀ := by
    have hPow : E₀^4≤E₀^2 := pow_le_pow_of_le_one hE₀ hE₁ (show (2:ℕ)≤4 by decide)
    have hSq : ENNReal.ofReal ε≤ENNReal.ofReal E₀^2 := by
      rw [show ε=E₀^4 from epsilon_eq C,←ENNReal.ofReal_pow hE₀]
      exact ENNReal.ofReal_le_ofReal hPow
    exact hSq.trans (show ENNReal.ofReal E₀^2≤T₀ from self_le_add_left _ _)
  let cutoffBill := ENNReal.ofReal (cutoffConstant C.L)
  let L := V0808GainTailNumerics.coeff C
  let P := V0808GainSquareBills.P C
  let A := V0808GainSquareBills.A C
  let U := Ωcoeff C
  let V := Avcoeff C
  have Ha : ENNReal.ofReal C.a≤1 := ENNReal.ofReal_le_one.mpr C.pars.2.1
  have hS₀ : 0≤cutoffConstant C.L := by unfold cutoffConstant;positivity
  have hLowerAv : ENNReal.ofReal (cutoffConstant C.L*M.toReal+L.toReal*C.a*T₀.toReal)≤(cutoffBill+L)*T₀ := by
    have n₁ : 0≤cutoffConstant C.L*M.toReal := mul_nonneg hS₀ ENNReal.toReal_nonneg
    have n₂ : 0≤L.toReal*C.a*T₀.toReal := mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg C.pars.1.le) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add n₁ n₂,ENNReal.ofReal_mul hS₀,ENNReal.ofReal_toReal hM,
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg C.pars.1.le),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (show L≠⊤ from ENNReal.ofReal_ne_top),ENNReal.ofReal_toReal hT,add_mul]
    exact add_le_add (mul_le_mul' le_rfl hTM)
      (mul_le_mul' ((mul_le_mul' le_rfl Ha).trans_eq (mul_one _)) le_rfl)
  have hNF : (∫⁻s,∫⁻v,F (s,v) ∂ρ₀ ∂μ)≤PF C*ENNReal.ofReal C.a*T₀ := by
    rcases hμLaw with hΩ|hAv
    · rw [hΩ]
      exact hFΩ.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
        ((self_le_add_right (P+U) A).trans (self_le_add_right _ V))) le_rfl) le_rfl)
    · rw [hAv]
      exact hFAv.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
        (show A+V≤P+U+A+V from by
          exact add_le_add (self_le_add_left _ _) le_rfl)) le_rfl) le_rfl)
  have bU : U*ENNReal.ofReal C.a*T₀≤(U+V)*T₀ :=
    mul_le_mul' ((mul_le_mul' le_rfl Ha).trans_eq (mul_one U) |>.trans (self_le_add_right _ _)) le_rfl
  have bV : V*ENNReal.ofReal C.a*T₀≤(U+V)*T₀ :=
    mul_le_mul' ((mul_le_mul' le_rfl Ha).trans_eq (mul_one V) |>.trans (self_le_add_left _ _)) le_rfl
  have bP : P*ENNReal.ofReal C.a*T₀≤(P+A)*T₀ :=
    mul_le_mul' ((mul_le_mul' le_rfl Ha).trans_eq (mul_one P) |>.trans (self_le_add_right _ _)) le_rfl
  have bA : A*ENNReal.ofReal C.a*T₀≤(P+A)*T₀ :=
    mul_le_mul' ((mul_le_mul' le_rfl Ha).trans_eq (mul_one A) |>.trans (self_le_add_left _ _)) le_rfl
  have bM : M≤(1+cutoffBill+L)*T₀ :=
    hTM.trans (by simpa only [one_mul] using mul_le_mul' ((self_le_add_right (1:ℝ≥0∞) cutoffBill).trans
      (self_le_add_right _ L)) (le_rfl : T₀≤T₀))
  have bR : ENNReal.ofReal (cutoffConstant C.L*M.toReal+L.toReal*C.a*T₀.toReal)≤(1+cutoffBill+L)*T₀ :=
    hLowerAv.trans (mul_le_mul' (by
      exact add_le_add (self_le_add_left _ _) le_rfl) le_rfl)
  have bI : I+(U+V)*T₀≤(1+U+V)*T₀ := by
    calc
      _ ≤ T₀+(U+V)*T₀ := add_le_add hTI le_rfl
      _ = _ := by ring
  have hBudget :
      4*((1+U+V)*T₀)+2*((1+cutoffBill+L)*T₀)+(P+A)*T₀+T₀=PG C*T₀ := by
    change _=(4*(1+U+V)+2*(1+cutoffBill+L)+P+A+1)*T₀
    ring
  have hNG : (∫⁻s,∫⁻v,G (s,v) ∂ρ₀ ∂μ)≤PG C*T₀ := by
    rcases hμLaw with hΩ|hAv
    · rw [hΩ]
      exact hGΩ.trans ((add_le_add (add_le_add (add_le_add
        (mul_le_mul' le_rfl ((add_le_add le_rfl bU).trans bI))
        (mul_le_mul' le_rfl bM)) bP) hTε).trans_eq hBudget)
    · rw [hAv]
      exact hGAv.trans ((add_le_add (add_le_add (add_le_add
        (mul_le_mul' le_rfl ((add_le_add le_rfl bV).trans bI))
        (mul_le_mul' le_rfl bR)) bA) hTε).trans_eq hBudget)
  have hBReal : B₀.toReal=C.q⁻¹^660*(1+I.toReal+J.toReal) := by
    have nq : 0≤C.q⁻¹ := by linarith [V0808GainTailNumerics.two_le C]
    unfold B₀
    rw [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by norm_num,hI₀⟩) hJ,
      ENNReal.toReal_add (by norm_num) hI₀,ENNReal.toReal_one,ENNReal.toReal_ofReal (pow_nonneg nq _)]
  have hSupp : ∀ᵐs ∂μ,s∈Icc (0:ℝ) (1/16) := by
    rcases hμLaw with rfl|rfl
    · exact VisitCoefficientNativeOmegaTonelli.survival_support d step
    · exact VisitPathLengthFTC.support d step
  have hWin : ∀ᵐs ∂μ,WindowData C.L Cw Φ (fun q=>(F q).toReal) (fun q=>(G q).toReal)
      (fun _=>C.q⁻¹^660*(1+I.toReal+J.toReal)) (fun _=>C.q⁻¹^660*(1+I.toReal+J.toReal)) s := by
    filter_upwards [hSupp] with s hs
    have hWs := hWindow s hs
    change WindowData C.L Cw Φ (fun q=>(F q).toReal) (fun q=>(G q).toReal)
      (fun _=>B₀.toReal) (fun _=>B₀.toReal) s at hWs
    simpa only [hBReal] using hWs
  have hPF : PF C*ENNReal.ofReal C.a*T₀≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ((payment_finite C).1) ENNReal.ofReal_ne_top) hT
  have hPG : PG C*T₀≠⊤ := ENNReal.mul_ne_top ((payment_finite C).2) hT
  have eF : PF C*ENNReal.ofReal C.a*T₀=ENNReal.ofReal ((C.a*(PF C).toReal)*
      (M.toReal+I.toReal+ξ*J.toReal+E₀^2)) := by
    nth_rewrite 1 [←ENNReal.ofReal_toReal hPF]
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal C.pars.1.le,htReal,
      mul_comm (PF C).toReal C.a]
  have eG : PG C*T₀=ENNReal.ofReal ((PG C).toReal*(M.toReal+I.toReal+ξ*J.toReal+E₀^2)) := by
    nth_rewrite 1 [←ENNReal.ofReal_toReal hPG]
    rw [ENNReal.toReal_mul,htReal]
  obtain ⟨iΦ,hΦ⟩ := V0808GainChronologicalMeasureContract.apply_bills C K μ hμ Φ mΦ F G mF mG
    M.toReal I.toReal J.toReal (PF C).toReal (PG C).toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hNF.trans_eq eF) (hNG.trans_eq eG) hWin
  rw [←htReal] at hΦ
  let : IsProbabilityMeasure ρ₀ := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  refine ⟨iΦ,hΦ,iΦ.integral_prod_left,?_⟩
  have hMean (s : ℝ) : |∫v,Φ (s,v) ∂ρ₀|≤∫v,|Φ (s,v)| ∂ρ₀ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=ρ₀) (fun v=>Φ (s,v)))
  exact (integral_mono iΦ.integral_prod_left.abs iΦ.abs.integral_prod_left hMean).trans
    ((integral_prod (fun q=>|Φ q|) iΦ.abs).symm.trans_le hΦ)

end
end ColdStartV13.V0808GainChronologicalMixedPaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedPaid.actual
