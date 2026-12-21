import ColdStartV13.V0808DirectLeafAverage
import ColdStartV13.V0808GainGridRootNumericalOrigin
import ColdStartV13.V0808OldBracketL1
import ColdStartV13.V0808InitialHEBRootProduct

/-! The sampled half-clock uses the original precision bracket. Its
positive density transfers almost-everywhere equalities to every low
unit window, including the first window, losing only its null endpoint.
The native origin is used twice over the actual clock mass 1/2. -/
namespace ColdStartV13.V0808TimeOriginalWindowMeasure
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint normalization normalization_pos)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.V0808OldBracketL1 (bracket_probability)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
noncomputable section
local notation "I" => Icc (0:ℝ) (1/2)

theorem of_bracket {L : ℝ} (hL : 1≤L) {b : ℝ} (hb : 10≤b)
    (hB : b+1≤endPoint L) {P : ℝ→Prop} (h : ∀ᵐ p ∂bracketMeasure L,P p) :
    ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc b (b+1)),P p := by
  let f : ℝ→ℝ≥0∞ := fun p=>ENNReal.ofReal (Real.exp (-p)/normalization L)
  have hf : Measurable f := (((Real.continuous_exp.comp continuous_neg).measurable).div_const _).ennreal_ofReal
  change ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioc 10 (endPoint L))).withDensity f,P p at h
  rw [ae_withDensity_iff hf] at h
  have h0 : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioc 10 (endPoint L)),P p :=
    h.mono (fun p hp=>hp (ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (normalization_pos hL)))))
  rw [←MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  refine (ae_mono (Measure.restrict_mono_set volume ?_)) h0
  exact fun p hp=>⟨lt_of_le_of_lt hb hp.1,hp.2.trans hB⟩

theorem interior_time : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,t∈Ioo (0:ℝ) (1/2) := by
  rw [←MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem zero :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (step : ℕ)
      (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ],
    let ζ := zeroLocal C.p C.H
    let S := ∫⁻ t in I,actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0)
    let D := ∫⁻ t in I,actualAvg C step Λ (fun _=>deltaEnergy C t Λ ζ 0)
    S+D≤ENNReal.ofReal ((base C)⁻¹^4) := by
  obtain ⟨J,hJ⟩ := V0808GainGridRootNumericalOrigin.Fit.zero_origin
  refine ⟨max 6602 (2*(J+3)+1),?_⟩
  intro d C hA i a step Λ _ ζ S D
  let Z := ENNReal.ofReal ((base C)⁻¹^4)
  have hN := V0808GainGridRootNumericalOrigin.native C i a J
    ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA)
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    bracket_probability (by exact_mod_cast C.pars.2.2)
  have hPrice (t : ℝ) (ht : t∈I) (x : Space d) (p : ℝ) :
      scoreEnergy C t Λ ζ 0 x (max 10 p)≤Z ∧ deltaEnergy C t Λ ζ 0 x (max 10 p)≤Z :=
    hJ C hN i a ht Λ ζ x (max 10 p) (le_max_left _ _)
  have half (F : ℝ→Space d→ℝ→ℝ≥0∞)
      (hF : ∀t∈I,∀ x p,F t x (max 10 p)≤Z) :
      (∫⁻ t in I,actualAvg C step Λ (fun _=>F t))≤ENNReal.ofReal (1/2:ℝ)*Z := by
    have point (t : ℝ) (ht : t∈I) : actualAvg C step Λ (fun _=>F t)≤Z := by
      unfold actualAvg
      have hp (x : Space d) : (∫⁻ p,F t x (max 10 p) ∂bracketMeasure C.L)≤Z := calc
        _ ≤ ∫⁻ _ : ℝ,Z ∂bracketMeasure C.L := lintegral_mono (hF t ht x)
        _ = Z := by rw [lintegral_const,measure_univ,mul_one]
      have hx : (∫⁻ x,∫⁻ p,F t x (max 10 p) ∂bracketMeasure C.L ∂Λ.fst)≤Z := calc
        _ ≤ ∫⁻ _ : Space d,Z ∂Λ.fst := lintegral_mono hp
        _ = Z := by rw [lintegral_const,measure_univ,mul_one]
      calc
        _ ≤ ∫⁻ _ : ℝ,Z ∂law d step := lintegral_mono (fun _=>hx)
        _ = Z := by rw [lintegral_const,measure_univ,mul_one]
    calc
      _ ≤ ∫⁻ _ in I,Z := lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono point)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm Z]
  have hS := half (fun t=>scoreEnergy C t Λ ζ 0) (fun t ht x p=>(hPrice t ht x p).1)
  have hD := half (fun t=>deltaEnergy C t Λ ζ 0) (fun t ht x p=>(hPrice t ht x p).2)
  change S+D≤Z
  calc
    _ ≤ ENNReal.ofReal (1/2:ℝ)*Z+ENNReal.ofReal (1/2:ℝ)*Z := add_le_add hS hD
    _ = Z := by
      rw [←add_mul,←ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

end
end ColdStartV13.V0808TimeOriginalWindowMeasure
#assert_standard_axioms ColdStartV13.V0808TimeOriginalWindowMeasure.of_bracket
#assert_standard_axioms ColdStartV13.V0808TimeOriginalWindowMeasure.zero
