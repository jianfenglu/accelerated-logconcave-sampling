import ColdStartV13.V0808DirectT4OuterDeltaRead
import ColdStartV13.V0808DirectLeadingWindowPhysical
import ColdStartV13.V0808DirectRelativeSquares
import ColdStartV13.VisitGainTimeInitialAvEnergy
import ColdStartV13.V0808GainTableMaximumFinite

/-! The actual sampled square uses the original length law and precision
bracket. The compact representative is equal to the native fitted time
residual's square for every original realization of that length. -/
namespace ColdStartV13.V0808DirectT4OuterDeltaSample
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808DirectNativeKernel (Param)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808DirectTapeFields (render deltaSq)
open ColdStartV13.V0808DirectFibreTonelli (raw)
open ColdStartV13.V0808DirectPhysicalBorel (clipClock_eq)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "P" => (ℝ×ℝ)×ℝ
local notation "I" => Icc (0:ℝ) (1/2)

def tapeCost (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (y : Tape C) : ℝ≥0∞ :=
  deltaSq C (render C Λ (zeroLocal C.p C.H) y)

def eCost (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : P→ℝ≥0∞ :=
  raw C Λ (zeroLocal C.p C.H) (tapeCost C Λ)

def cost (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : P→ℝ :=
  fun z=>(eCost C Λ z).toReal

theorem nonneg (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (z : P) : 0≤cost C Λ z :=
  ENNReal.toReal_nonneg

private theorem tape_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (tapeCost C Λ) :=
  ((V0808DirectTapeFields.delta_meas C).norm.pow_const 2 |>.ennreal_ofReal).comp
    (V0808DirectTapeFields.render_meas C Λ (zeroLocal C.p C.H))

theorem fixed_compact (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {t s p : ℝ} (ht : t∈I) (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    eCost C Λ ((t,s),p)=∫⁻x,V0808MixedEarnedDelta.original C Λ t s x p ∂Λ.fst := by
  unfold eCost raw
  apply lintegral_congr
  intro x
  change (let q : Param d := ((s,x),p)
    ∫⁻ y,tapeCost C Λ ((t,q),y)
      ∂(ColdStartV13.VisitRetainedArrayBayes.sourceRetainedJoint (Λ.condKernel x)
        (ColdStartV13.VisitCoefficientSourceBochner.axis (V0808DirectNativeKernel.β q)
          (V0808DirectNativeKernel.e C (zeroLocal C.p C.H) q))
        (V0808DirectNativeKernel.β q)).fst)=_
  have hs' : V0808DirectNativeKernel.s (d:=d) ((s,x),p)=s := clip_eq hs
  have hp' : V0808DirectNativeKernel.β (d:=d) ((s,x),p)=VisitSparePhysical.precisionGain p := by
    unfold V0808DirectNativeKernel.β V0808DirectNativeKernel.p
    rw [max_eq_right hp]
    rfl
  simp only [tapeCost,deltaSq,render,V0808DirectPhysicalBorel.clipped,
    clipClock_eq ht,V0808DirectPhysicalBorel.Δ,V0808DirectNativeKernel.x,
    V0808DirectNativeKernel.e,hs',hp',V0808MixedEarnedDelta.original]
  rfl

theorem actual_read (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈I) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let s := sampleLength (1/16) D.g₁ D.g₂
    cost D.C Λ ((t,s),p)=∫ y,‖delta D E t y‖^2 ∂D.fullLaw E p := by
  let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let s := sampleLength (1/16) D.g₁ D.g₂
  change cost D.C Λ ((t,s),p)=∫ y,‖delta D E t y‖^2 ∂D.fullLaw E p
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small D.g₁ D.g₂
  have hD := (V0808MixedT4RawDeltaSquare.actual D hξ hpaths ht hp E he rp).2
  unfold cost
  rw [fixed_compact D.C Λ ht hs hp,←V0808DirectT4OuterDeltaRead.fixed D hξ hpaths ht hp E he,
    ←ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ (fun y=>sq_nonneg ‖delta D E t y‖))]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun y=>sq_nonneg ‖delta D E t y‖))

theorem sampled_finite (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (B : ℝ≥0∞) (hB : B≠⊤)
    (hPaid : ∀ t∈I, V0808DirectLeafAverage.actualAvg C step Λ
      (V0808DirectPhysicalSquarePrice.deltaEnergy C t Λ (zeroLocal C.p C.H))≤B) :
    Measurable (cost C Λ) ∧ Integrable (cost C Λ) (window C step) ∧
      (∫ z,cost C Λ z ∂window C step)≤(ENNReal.ofReal (1/2:ℝ)*B).toReal := by
  let ζ := zeroLocal C.p C.H
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  obtain ⟨hMeas,hEq⟩ := V0808DirectFibreTonelli.actual C step Λ ζ M hM
    (tapeCost C Λ) (tape_meas C Λ)
  have hQ := V0808DirectRelativeSquares.delta C step Λ ζ M hM
  have hInt : (∫⁻z,eCost C Λ z ∂window C step)≤ENNReal.ofReal (1/2:ℝ)*B := by
    change (∫⁻z,raw C Λ ζ (tapeCost C Λ) z ∂window C step)≤_
    rw [hEq]
    refine hQ.trans ?_
    calc
      _ ≤ ∫⁻ _ in I,B := lintegral_mono_ae
        ((ae_restrict_mem (μ:=volume) measurableSet_Icc).mono hPaid)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm B]
  have hCap : ENNReal.ofReal (1/2:ℝ)*B≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hf := ne_top_of_le_ne_top hCap hInt
  have hm : Measurable (eCost C Λ) := hMeas
  refine ⟨ENNReal.measurable_toReal.comp hm,
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  unfold cost
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  exact ENNReal.toReal_mono hCap hInt

/-- The only size restriction is the paper's universal large schedule
parameter, inherited from the verified physical zero-length anchor. -/
theorem paid : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (step : ℕ) (_u : C.ClockChoice)
      (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ (Ipos : ℝ≥0∞),Ipos≠⊤ →
      let B := ENNReal.ofReal C.a*VisitGainTimeInitialAvEnergy.polynomial C*
        VisitGainTimeInitialAvEnergy.budget C step Λ ν Ipos
      Measurable (cost C Λ) ∧ Integrable (cost C Λ) (window C step) ∧
        (∫ z,cost C Λ z ∂window C step)≤(ENNReal.ofReal (1/2:ℝ)*B).toReal := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialAvEnergy.actual
  refine ⟨Amin,?_⟩
  intro d C hC i a step u Λ _ ν _ hKL Ipos hI B
  have h₁ : ClockScheduledHstarPrice.Data.pricePolynomial C.q⁻¹≠⊤ := by
    unfold ClockScheduledHstarPrice.Data.pricePolynomial
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.ofReal_ne_top⟩))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)⟩)
  have h₂ : VisitGainTimeInitialAvEnergy.polynomial C≠⊤ := by
    unfold VisitGainTimeInitialAvEnergy.polynomial
    exact ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁⟩
  have h₃ : VisitGainTimeInitialAvEnergy.budget C step Λ ν Ipos≠⊤ := by
    unfold VisitGainTimeInitialAvEnergy.budget
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨V0808GainTableMaximumFinite.fin C step Λ ν hKL,hI⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  have hB : B≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂) h₃
  exact sampled_finite C step Λ B hB (fun _ ht=>(hA C hC i a step ht u Λ ν hKL Ipos (zeroLocal C.p C.H)).2)

end
end ColdStartV13.V0808DirectT4OuterDeltaSample

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterDeltaSample.actual_read
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterDeltaSample.paid
