import ColdStartV13.V0808GainChronologicalFreshQuote
import ColdStartV13.V0808GainChronologicalZeroRejoin
import ColdStartV13.V0808GainChronologicalFTCPrice
import ColdStartV13.V0808GainChronologicalAngularProfiles
import ColdStartV13.V0808GainChronologicalRatePoly
import ColdStartV13.V0808GainAllPathFromRates
import ColdStartV13.StandardAxiomAudit

/-! Close the chronological hGain on the literal two paid rates and
two exact native endpoint payments. Entering prefixes and the full-tree
clock use the already-identified same-law copies. The all-path output
uses the original M, T, and scalar absorption with a common coefficient. -/
namespace ColdStartV13.V0808GainChronologicalClosed
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitActualPathHessianPrice (pathRadius)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open V0808GainAllChartBook (height)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainChronologicalPrefixReduce (leaf)
open V0808GainChronologicalRatePaid (Amin select frames read_spare)
open V0808GainAllPathReceiver (NativePrimitives gainAll weightedProfile)
open V0808GainChronologicalFTCPrice (eta)
open V0808OldPositionFisher (prior)
open V0808OldBracketL1 (likelihood)
open V0808MixedT4WeightedQ (canonical)
open V0808TimeOriginalPrefix (F C₀)
open V0106PrefixReceiver (Hist n theta M T)
open V0808GainTimeSharedCoefficient (QEnvelope)
open VisitLengthDensity (law hi)
open VisitLengthOmega (omega)
open HeatTail (heatLaw)
open private common_budget angle_cap from ColdStartV13.V0808GainAllPathReceiver
open private p_support from ColdStartV13.V0808TimeOriginalPrefix
open scoped Interval
noncomputable section

def gain {d : ℕ} (C : Data d) := eta C+C.a

theorem envelope (ok : ∀ {d : ℕ},Data d→Prop) : QEnvelope gain ok := by
  obtain ⟨N,m,B,hB,h⟩ := V0808GainChronologicalRatePoly.envelope ok
  refine ⟨N,m,B+1,by linarith,?_⟩
  intro d C hA hOk
  have hq : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
  have ha : C.a≤Real.sqrt C.a := by
    have hs : Real.sqrt C.a≤1 := Real.sqrt_le_one.mpr C.pars.2.1
    nlinarith only [Real.sq_sqrt C.pars.1.le,
      mul_nonneg (Real.sqrt_nonneg C.a) (sub_nonneg.mpr hs)]
  have hb : C.a≤C.q⁻¹^m*Real.sqrt C.a := by
    refine ha.trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hq) (Real.sqrt_nonneg C.a)
  unfold gain
  exact (add_le_add (h C hA hOk) hb).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem nativePrimitives :
    ∃ N : ℕ,∀ {d : ℕ} (C : Data d),N≤C.A → 0<d →
      ∀ (hist : Hist) (step : ℕ) (r : Path C),leaf C r.row → 0<t₀ C r →
      NativePrimitives C hist step r (gain C) := by
  obtain ⟨A,hFresh⟩ := V0808GainChronologicalFreshQuote.actual
  refine ⟨max A Amin,?_⟩
  intro d C hA hd hist step r hLeaf hτ
  have hNotStar : r.row≠some none := fun hr=>by simp only [hr,V0808GainChronologicalPrefixReduce.leaf] at hLeaf
  obtain ⟨E,c,g⟩ := select C r
  obtain ⟨hE,hI⟩ := frames C r hNotStar E c g
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
  let k := likelihood C (n C) (theta C) hist step
  let ρ := pathRadius (C.w r.start r.clock r.row).d
  let D := (lift (d:=d) c).adjoint
  let μ := law d (step+1)
  let : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let π := bracketMeasure C.L
  let : SFinite π := by unfold π bracketMeasure;infer_instance
  let τ := t₀ C r
  let B := T C hist (step+1)
  let J := V0808GainChronologicalActualFTC.pair ζ E k (prior C) (ρ^2) D
  let J₀ := V0808GainChronologicalActualFTC.zeroPair ζ E k (prior C) (ρ^2) D
  let Rₛ := V0808GainChronologicalActualFTC.lengthRate Λ ζ E k (prior C) (ρ^2) D
  let Rζ := V0808GainChronologicalActualFTC.angleRate Λ ζ E k (prior C) (ρ^2) D
  let Δ := fun z=>J z-J₀ z
  have hξ : 0<theta C := (V0808DirectFourthWidth.actual_inputs C).2.1
  obtain ⟨mJ,_,mRₛ,mRζ,hLength,hAngle,hEndpoints⟩ :=
    V0808GainChronologicalActualFTC.actual C hξ hist step ζ (sq_pos_of_pos g.radPos) E hE hI g.inverse
      g.pos g.spare g.shift D (read_spare C r g)
  obtain ⟨hKL,_,_,_,hB⟩ := common_budget C hist step
  obtain ⟨_,_,iθ,iθw⟩ := V0808GainChronologicalAngularProfiles.actual C r hist step ν E c g hKL
  obtain ⟨Eₛ,Eζ,iRₛ,iRζ,iEₛ,iEζ,hSplit,hSplitζ,hPaid⟩ :=
    V0808GainChronologicalFTCPrice.actual C ((le_max_right _ _).trans hA) hd r hNotStar hτ hist step E c g mRζ iθw
  obtain ⟨i0,hZero,A₀,P,hAnchor,hPoint,hSlices,iP,hPrice⟩ :=
    hFresh C ((le_max_left _ _).trans hA) hist step r hLeaf E c g J J₀ hEndpoints
  have hFTC : ∀ᵐ p ∂π,∀s∈Icc (0:ℝ) hi,
      IntervalIntegrable (fun u=>Rₛ (u,p)) volume 0 s ∧ J (s,p)-J (0,p)=∫u in (0:ℝ)..s,Rₛ (u,p) :=
    (p_support C).mono (fun p hp s hs=>hLength s hs p hp)
  have hAngle' : ∀ᵐ z ∂μ.prod π,Δ z=∫ϑ,Rζ (ϑ,z) ∂V0808GainChronologicalReceiver.angleLaw := by
    have hμ : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16) := VisitPathLengthFTC.support d (step+1)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae (p_support C)] with z hs hp
    exact hAngle z.1 hs z.2 hp
  let Jshift := fun z : ℝ×ℝ=>J (0,z.2)
  have mShift : Measurable Jshift := mJ.comp (measurable_const.prodMk measurable_snd)
  obtain ⟨iDiff,_⟩ := V0808GainChronologicalPrimitiveSplice.length d (step+1) π
    (fun z=>J z-Jshift z) Rₛ (mJ.sub mShift) mRₛ iRₛ hFTC
  have iShift : Integrable Jshift (μ.prod π) :=
    MeasureTheory.measurePreserving_snd.integrable_comp_of_integrable i0
  have iJ : Integrable J (μ.prod π) :=
    (iDiff.add iShift).congr (ae_of_all _ (fun z=>by change J z-Jshift z+Jshift z=J z;ring))
  obtain ⟨iΔ,_⟩ := V0808GainChronologicalPrimitiveSplice.angular d (step+1) π Δ Rζ iRζ hAngle'
  let fresh := fun s=>∫p,P (s,p) ∂π
  have hRejoin := V0808GainChronologicalZeroRejoin.actual μ π J J₀ A₀ P (F
    (canonical C (n C) hist step 0 0 0) τ) iJ iΔ hSlices hPoint hAnchor
  have hτ₁ : τ≤1/2 := by
    unfold τ t₀
    cases r.row with
    | none => exact r.start.property.2
    | some j =>
      cases j with
      | none => exact le_rfl
      | some j =>
        change Quadrature.node ((2^C.p)^2) j.1.val/2≤1/2
        linarith only [(QuadratureError.node_mem_unitInterval ((2^C.p)^2) j.1.val).2]
  have hPriceCap : τ*C.a≤(1/2:ℝ)*C.a := mul_le_mul_of_nonneg_right hτ₁ C.pars.1.le
  have hFreshCap := hPrice.trans (mul_le_mul_of_nonneg_right hPriceCap hB)
  have hZeroCap := hZero.trans (mul_le_mul_of_nonneg_right hPriceCap hB)
  have hSame : eta C+(1/2:ℝ)*C.a+(1/2:ℝ)*C.a=gain C := by unfold gain;ring
  rw [←hSame]
  exact V0808GainAllPathFromRates.actual C hist step r J Rₛ Δ Rζ Eₛ Eζ fresh
    (eta C) ((1/2:ℝ)*C.a) ((1/2:ℝ)*C.a) mJ mRₛ i0 iRₛ iRζ hFTC hAngle'
    iEₛ iEζ iP iθ iθw hSplit hSplitζ hRejoin hPaid hFreshCap hZeroCap

private theorem nonnegative_clock {d : ℕ} (C : Data d) (r : Path C) : 0≤t₀ C r := by
  unfold t₀
  cases r.row with
  | none => exact r.start.property.1
  | some a =>
    cases a with
    | none => norm_num [ClockScheduledTableAddresses.time]
    | some a =>
      exact div_nonneg (QuadratureError.node_mem_unitInterval ((2^C.p)^2) a.1.val).1 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem hGain :
    ∃ N : ℕ,∀ {d : ℕ} (C : Data d),N≤C.A → 0<d →
    ∀ (hist : Hist) (step : ℕ),
      let D := canonical C (n C) hist step 0 0 0
      let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
      letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
      let μ := law d (step+1)
      ∀r : Path C,|(t₀ C r)^2*omega d (step+1) (Kpath C Λ r)-
        t₀ C r*(∫s,F D (t₀ C r) s-C₀ D ∂μ)|≤
        (1/4:ℝ)*M C hist (step+1)+gainAll gain C*T C hist (step+1) := by
  obtain ⟨A,hP⟩ := nativePrimitives
  refine ⟨A,?_⟩
  intro d C hA hd hist step D Λ μ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let I := V0808InitialHeldOldFisherCanonical.fisher C (n C) (theta C) hist step
  obtain ⟨hKL,hI,hM,hT,hT₀⟩ := common_budget C hist step
  have hη : 0≤gain C := add_nonneg (V0808GainChronologicalRatePoly.nonneg C) C.pars.1.le
  have hκ : 0≤gainAll gain C := add_nonneg hη
    (mul_nonneg ENNReal.toReal_nonneg C.pars.1.le)
  have hM₀ : 0≤M C hist (step+1) := ENNReal.toReal_nonneg
  let R := fun (τ : ℝ) (K : ℝ→ℝ)=>
    |τ^2*omega d (step+1) K-τ*(∫s,F D τ s-C₀ D ∂μ)|≤
      (1/4:ℝ)*M C hist (step+1)+gainAll gain C*T C hist (step+1)
  have hLeaf (r : Path C) (hr : leaf C r.row) : R (t₀ C r) (Kpath C Λ r) := by
    by_cases hz : t₀ C r=0
    · simpa [R,hz] using add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1/4) hM₀)
        (mul_nonneg hκ hT₀)
    have hp := lt_of_le_of_ne (nonnegative_clock C r) (Ne.symm hz)
    obtain ⟨J,E,e,f,iJ,iF,iθ,iθw,hΩ,hAv,hPay⟩ := hP C hA hd hist step r hr hp
    have hPay' : |t₀ C r*e|+|t₀ C r*f|+|t₀ C r*omega d (step+1) E|+
        |t₀ C r*(J 0-C₀ D)|≤gain C*(V0808GainAvTail.bill C (step+1) Λ ν I).toReal := by
      rw [hT]
      exact hPay
    have hh := V0808GainAllPathReceiver.weighted_row C (step+1) Λ ν hKL I hI r (C₀ D) (gain C)
      J (F D (t₀ C r)) E e f iθ iθw iJ iF hΩ hAv hPay'
    have hMaxFin := V0808GainTableMaximumFinite.fin C (step+1) Λ ν hKL
    rw [(V0808GainMaximumReadback.actual C (step+1) Λ hMaxFin).2.2,hM,hT] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (angle_cap C) hM₀) le_rfl)
  intro r
  change R (t₀ C r) (Kpath C Λ r)
  cases hr : r.row with
  | none => exact hLeaf r (by rw [hr];trivial)
  | some a =>
    cases a with
    | none =>
      apply V0808GainChronologicalStarReduce.transfer C Λ R r hr
      intro r' he
      exact hLeaf r' (by rw [he];trivial)
    | some b =>
      obtain ⟨i,a⟩ := b
      cases a with
      | none => exact hLeaf r (by rw [hr];trivial)
      | some a =>
        obtain ⟨a,b⟩ := a
        cases b with
        | some b => exact hLeaf r (by rw [hr];trivial)
        | none =>
          have hξ : 0<theta C := (V0808DirectFourthWidth.actual_inputs C).2.1
          obtain ⟨r',hr',hClock,hK⟩ := V0808GainChronologicalPrefixReduce.transfer C hξ hist step r i a hr
          unfold R
          rw [hK,hClock]
          exact hLeaf r' hr'


end
end ColdStartV13.V0808GainChronologicalClosed
#assert_standard_axioms ColdStartV13.V0808GainChronologicalClosed.nativePrimitives
#assert_standard_axioms ColdStartV13.V0808GainChronologicalClosed.hGain
