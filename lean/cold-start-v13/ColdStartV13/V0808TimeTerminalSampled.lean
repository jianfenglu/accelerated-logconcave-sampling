import ColdStartV13.V0808TimeTerminalHEB
import ColdStartV13.V0808DirectT4OuterSample
import ColdStartV13.V0903QuantitativeLengthRealize

/-! Terminal caps on the outer clock × *sampled-length* measure for the
literal compact envelope functions. Length realizations are chosen only
inside a pointwise proof, not as a measurable family of physical charts. -/
namespace ColdStartV13.V0808TimeTerminalSampled
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitLengthDensity (law lo hi)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal pricedRead)
open ColdStartV13.V0808InitialHEBWeightedRay (gram)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectT4OuterSample (sampledMeasure)
open ColdStartV13.V0808TimeTerminalCompact (cap)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Clock" => Icc (0:ℝ) (1/2)

def H (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (I : ℝ≥0∞) (t s p : ℝ) : ℝ≥0∞ :=
  2*I+(2*(∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst)+
      (pricedRead (grid:=C.p) C.H Λ s p (star C t)+
        ENNReal.ofReal ((12*priceC C.q)^2*C.a)*pricedRead (grid:=C.p) C.H Λ s p (gram C)))

def F (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (t s p : ℝ) : ℝ≥0∞ :=
  ∫⁻x,V0808MixedEarnedDelta.original C Λ t s x p ∂Λ.fst

theorem supported (d step : ℕ) :
    ∀ᵐ z ∂sampledMeasure d step,z.1∈Clock ∧ z.2∈Ioo lo hi := by
  let μ := (volume : Measure ℝ).restrict Clock
  let ρ := law d step
  have ht : ∀ᵐ t ∂μ,t∈Clock := ae_restrict_mem measurableSet_Icc
  have hs : ∀ᵐ s ∂ρ,s∈Ioo lo hi :=
    (ae_add_measure_iff.mp (V0903QuantitativeLengthRealize.support d step)).1
  exact ((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ρ)).ae ht).and
    ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ρ)).ae hs)

theorem actual :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ),
      let Λ := phaseLaw C.frame depth ξ hist (step+1)
      letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
      let I := fisher C depth ξ hist step
      let ν := heatLaw (V0808OldPositionFisher.prior C) 1
      let K := Data.excess Λ ν
      ∀ᵐ z ∂sampledMeasure d step, ∀ p∈Ioc (endPoint C.L) (endPoint C.L+2),
        (F C Λ z.1 z.2 p).toReal ≤ (2:ℝ)^(20*(C.L:ℝ))*cap I K ∧
        (H C Λ I z.1 z.2 p).toReal + (2:ℝ)^(-4*(C.L:ℝ))
          ≤ (2:ℝ)^(20*(C.L:ℝ))*cap I K := by
  obtain ⟨A,hA⟩ := V0808TimeTerminalCompact.compact
  obtain ⟨B,hB⟩ := V0808TimeTerminalHEB.original
  refine ⟨max A B,?_⟩
  intro d C hAB i a u depth ξ hξ hist step Λ I ν K
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let : IsProbabilityMeasure (V0808OldPositionFisher.prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw _ 1
  have hKL := V0808GainOldEntropy.actual C.frame depth hξ hist step (V0808OldPositionFisher.prior C)
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hb : 0≤C.q⁻¹ := (show (0:ℝ)≤2 by norm_num).trans (V0808InitialHighNumeric.qInv_ge_two C)
  filter_upwards [supported d step] with z hz
  intro p hp
  have hp₀ : 10≤p := by
    have hL := Nat.cast_nonneg (α:=ℝ) C.L
    have h := hp.1; unfold endPoint at h; linarith
  have hpU : p≤endPoint C.L+6 := by linarith only [hp.2]
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hz.2
  let D : Inputs d := ⟨C,depth,ξ,hist,step,C.H-1+1,VisitTerminalAllLabels.size C.p (C.H-1),
    0,g,0,VisitTerminalAllLabels.paths C.p (C.H-1)⟩
  have hpaths : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  have hs := VisitGaussianDirection.sampleLength_small g 0
  rw [hg] at hs
  have hCF := (hA C ((le_max_left _ _).trans hAB) i a u Λ ν hKL hz.1 hs hp₀ hpU).1
  have hW := hB D ((le_max_right _ _).trans hAB) i a u hξ hpaths hz.1 hp₀ hpU
  change H C Λ I z.1 (VisitOuterArithmetic.sampleLength (1/16) g 0) p≤_ at hW
  rw [hg] at hW
  have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨by simp,hK⟩)) hCF
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hb _),
      ENNReal.toReal_add (by simp) hK,ENNReal.toReal_one] at hi
  have hFC : (F C Λ z.1 z.2 p).toReal≤(C.q⁻¹)^660*cap I K := hi.trans
    (mul_le_mul_of_nonneg_left (by unfold cap;linarith [I.toReal_nonneg]) (pow_nonneg hb _))
  have hFR := V0808TimeTerminalCompact.absorb C (j:=660) (by decide) I K hFC
  refine ⟨(le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) _)).trans hFR,?_⟩
  have hR : 0≤2*I.toReal+(2*((C.q⁻¹)^660*(1+K.toReal))+(C.q⁻¹)^106*K.toReal) :=
    add_nonneg (mul_nonneg (by norm_num) I.toReal_nonneg)
    (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hb _) (add_nonneg zero_le_one K.toReal_nonneg)))
      (mul_nonneg (pow_nonneg hb _) K.toReal_nonneg))
  exact V0808TimeTerminalCompact.absorb_both C I K
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hW).trans_eq (ENNReal.toReal_ofReal hR))

end
end ColdStartV13.V0808TimeTerminalSampled
#assert_standard_axioms ColdStartV13.V0808TimeTerminalSampled.supported
#assert_standard_axioms ColdStartV13.V0808TimeTerminalSampled.actual
