import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import ColdStartV13.StandardAxiomAudit

/-! A signed local force estimate is paid only *after* summing nodes and
integrating their clocks. Do not take absolute values row by row on the
main score contribution. Only the lag is paid in absolute value. -/
namespace ColdStartV13.V0106RateFubini
open Set MeasureTheory
open scoped ENNReal

variable {ι T P : Type*} [Fintype ι] [MeasurableSpace T] [MeasurableSpace P]

/-- Signed branch of Fubini with a nonnegative extended majorant on the
lag. Finiteness of the rate and the lag price implies integrability of
each signed main contribution, not merely existence of a totalized integral. -/
theorem signed_rate_sum (μ : Measure T) (ν : Measure P) [SFinite μ] [SFinite ν]
    (R S B : ι → T×P → ℝ) (L : ι → T×P → ℝ≥0∞)
    (hR : ∀ i, Integrable (R i) (μ.prod ν))
    (hS : ∀ i, Measurable (S i)) (hB : ∀ i, Measurable (B i))
    (hL : ∀ i, Measurable (L i))
    (hSplit : ∀ i, R i =ᵐ[μ.prod ν] fun z => S i z+B i z)
    (hDom : ∀ i, ∀ᵐ z ∂μ.prod ν, ENNReal.ofReal |B i z| ≤ L i z)
    (hFinite : (∫⁻ z, ∑ i, L i z ∂μ.prod ν) ≠ ⊤) :
    (∀ i, Integrable (S i) (μ.prod ν)) ∧
    (∑ i, ∫ z, R i z ∂μ.prod ν) ≤
      (∫ p, |∑ i, ∫ t, S i (t,p) ∂μ| ∂ν) +
        (∫⁻ z, ∑ i, L i z ∂μ.prod ν).toReal := by
  classical
  let ρ := μ.prod ν
  let ℒ := fun z : T×P => ∑ i, L i z
  have hFi (i : ι) : (∫⁻ z, L i z ∂ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite (lintegral_mono fun z =>
      Finset.single_le_sum (fun j _ => (show 0 ≤ L j z from bot_le)) (Finset.mem_univ i))
  have hBI (i : ι) : Integrable (B i) ρ := by
    refine ⟨(hB i).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using
      (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (hFi i) (lintegral_mono_ae (hDom i))))
  have hSI (i : ι) : Integrable (S i) ρ := by
    have hi : Integrable (S i) ρ := by
      apply ((hR i).sub (hBI i)).congr
      filter_upwards [hSplit i] with z hz
      change R i z-B i z=S i z
      rw [hz,add_sub_cancel_right]
    exact ⟨(hS i).aestronglyMeasurable, hi.2⟩
  refine ⟨hSI,?_⟩
  have hSum (i : ι) : (∫ z, R i z ∂ρ)=(∫ z, S i z ∂ρ)+(∫ z, B i z ∂ρ) := by
    rw [integral_congr_ae (hSplit i), integral_add (hSI i) (hBI i)]
  have hSInt (i : ι) : Integrable (fun p => ∫ t, S i (t,p) ∂μ) ν :=
    (hSI i).swap.integral_prod_left
  have hSwap (i : ι) : (∫ z, S i z ∂ρ)=(∫ p,∫ t, S i (t,p) ∂μ ∂ν) :=
    integral_prod_symm _ (hSI i)
  have hSS : (∑ i, ∫ z, S i z ∂ρ)≤∫ p, |∑ i, ∫ t, S i (t,p) ∂μ| ∂ν := by
    simp_rw [hSwap]
    rw [← integral_finsetSum _ fun i _ => hSInt i]
    apply integral_mono (integrable_finsetSum _ (fun i _ => hSInt i))
      ((integrable_finsetSum _ (fun i _ => hSInt i)).abs)
    exact fun _ => le_abs_self _
  have hBB : (∑ i, ∫ z, B i z ∂ρ)≤(∫⁻ z, ℒ z ∂ρ).toReal := by
    have hi (i : ι) : (∫ z, B i z ∂ρ) ≤ (∫⁻ z, L i z ∂ρ).toReal := by
      have ha := ofReal_integral_eq_lintegral_ofReal (hBI i).abs
        (ae_of_all _ (fun z => abs_nonneg (B i z)))
      have h := ENNReal.toReal_mono (hFi i) (lintegral_mono_ae (hDom i))
      rw [← ha,ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at h
      exact (integral_mono (hBI i) (hBI i).abs (fun _ => le_abs_self _)).trans h
    exact (Finset.sum_le_sum fun i _ => hi i).trans_eq (by
      unfold ℒ
      rw [lintegral_finsetSum _ (fun i _ => hL i),
        ENNReal.toReal_sum (fun i _ => hFi i)])
  change (∑ i, ∫ z, R i z ∂ρ) ≤ _ + (∫⁻ z, ℒ z ∂ρ).toReal
  simp_rw [hSum,Finset.sum_add_distrib]
  exact add_le_add hSS hBB

end ColdStartV13.V0106RateFubini

#assert_standard_axioms ColdStartV13.V0106RateFubini.signed_rate_sum
