import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Convert the signed extended entropy budget to its real-valued
one-step form without silently allowing an infinite pre-noise entropy.
Separating the positive and negative parts preserves the sign of the
entire source RHS and is equivalent to the finite real inequality. -/
namespace ColdStartV13.KineticExtendedBudget
open MeasureTheory Filter
open scoped ENNReal MeasureTheory
noncomputable section

variable {S H : Type*} [MeasurableSpace S] [MeasurableSpace H]

theorem finite_signed_budget {A B : ℝ≥0∞} {c : ℝ} (hB : B ≠ ⊤)
    (h : A+ENNReal.ofReal (-c) ≤ B+ENNReal.ofReal c) :
    A ≠ ⊤ ∧ A.toReal-B.toReal ≤ c := by
  have hdom : A ≤ B+ENNReal.ofReal c := (le_add_right (le_refl _)).trans h
  have hR : B+ENNReal.ofReal c ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hB,ENNReal.ofReal_ne_top⟩
  have hA := ne_top_of_le_ne_top hR hdom
  have hr := ENNReal.toReal_mono hR h
  rw [ENNReal.toReal_add hA ENNReal.ofReal_ne_top,ENNReal.toReal_add hB ENNReal.ofReal_ne_top] at hr
  refine ⟨hA,?_⟩
  by_cases hc : 0 ≤ c
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc),ENNReal.toReal_zero,
      ENNReal.toReal_ofReal hc] at hr
    linarith
  · have hn := le_of_not_ge hc
    rw [ENNReal.ofReal_eq_zero.mpr hn,ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hn)] at hr
    linarith

private theorem integral_toReal_eq {ν : Measure S} {f : S→ℝ≥0∞}
    (hM : Measurable f) (hF : (∫⁻ s, f s ∂ν) ≠ ⊤) :
    Integrable (fun s => (f s).toReal) ν ∧
      (∫ s, (f s).toReal ∂ν) = (∫⁻ s, f s ∂ν).toReal := by
  have hi := integrable_toReal_of_lintegral_ne_top hM.aemeasurable hF
  have hh := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hc : (∫⁻ s, ENNReal.ofReal (f s).toReal ∂ν) = ∫⁻ s, f s ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_lt_top hM hF] with s hs
    exact ENNReal.ofReal_toReal hs.ne
  rw [hc] at hh
  exact ⟨hi,by
    rw [← hh,ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]⟩

theorem signed_budget_finite_and_real {μ : Measure H} {ν : Measure S}
    [SFinite μ] [SFinite ν] {A B : H×S→ℝ≥0∞} {c : H→ℝ}
    (hAM : Measurable A) (hBM : Measurable B)
    (hB : (∫⁻ z, B z ∂(μ.prod ν)) ≠ ⊤)
    (hC : (∫⁻ k, ENNReal.ofReal (c k) ∂μ) ≠ ⊤)
    (h : ∀ᵐ k ∂μ,
      (∫⁻ s, A (k,s) ∂ν)+ENNReal.ofReal (-c k) ≤
      (∫⁻ s, B (k,s) ∂ν)+ENNReal.ofReal (c k)) :
    (∫⁻ z, A z ∂(μ.prod ν)) ≠ ⊤ ∧
      ∀ᵐ k ∂μ, Integrable (fun s => (A (k,s)).toReal) ν ∧
        Integrable (fun s => (B (k,s)).toReal) ν ∧
        (∫ s, (A (k,s)).toReal-(B (k,s)).toReal ∂ν) ≤ c k := by
  have hB' : (∫⁻ k, ∫⁻ s, B (k,s) ∂ν ∂μ) ≠ ⊤ := by
    rw [← lintegral_prod B hBM.aemeasurable]
    exact hB
  have hu : ∀ᵐ k ∂μ, (∫⁻ s, A (k,s) ∂ν) ≤ (∫⁻ s, B (k,s) ∂ν)+ENNReal.ofReal (c k) :=
    h.mono fun _ hk => (le_add_right (le_refl _)).trans hk
  have hAA : (∫⁻ z, A z ∂(μ.prod ν)) ≠ ⊤ := by
    rw [lintegral_prod A hAM.aemeasurable]
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae hu)
    rw [lintegral_add_left hBM.lintegral_prod_right']
    exact ENNReal.add_ne_top.mpr ⟨hB',hC⟩
  refine ⟨hAA,?_⟩
  filter_upwards [h,ae_lt_top hBM.lintegral_prod_right' hB'] with k hk hb
  obtain ⟨ha,hr⟩ := finite_signed_budget hb.ne hk
  obtain ⟨hAI,hea⟩ := integral_toReal_eq (hAM.comp (measurable_const.prodMk measurable_id)) ha
  obtain ⟨hBI,heb⟩ := integral_toReal_eq (hBM.comp (measurable_const.prodMk measurable_id)) hb.ne
  refine ⟨hAI,hBI,?_⟩
  change Integrable (fun s => (A (k,s)).toReal) ν at hAI
  change Integrable (fun s => (B (k,s)).toReal) ν at hBI
  change (∫ s, (A (k,s)).toReal ∂ν) = (∫⁻ s, A (k,s) ∂ν).toReal at hea
  change (∫ s, (B (k,s)).toReal ∂ν) = (∫⁻ s, B (k,s) ∂ν).toReal at heb
  rw [integral_sub hAI hBI,hea,heb]
  exact hr

end
end ColdStartV13.KineticExtendedBudget

#print axioms ColdStartV13.KineticExtendedBudget.signed_budget_finite_and_real

#assert_standard_axioms ColdStartV13.KineticExtendedBudget.signed_budget_finite_and_real
#print axioms ColdStartV13.KineticExtendedBudget.signed_budget_finite_and_real
