import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitAdjointHilbertPair

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace ENNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_pair_energy (μ : Measure Ω) (f g : Ω → E)
    (hF : MemLp f 2 μ) (hG : MemLp g 2 μ) :
    Integrable (fun z => ⟪f z,g z⟫) μ ∧
    |∫ z, ⟪f z,g z⟫ ∂μ| ≤
      √(∫ z, ‖f z‖^2 ∂μ) * √(∫ z, ‖g z‖^2 ∂μ) := by
  have hFn : MemLp (fun z => ‖f z‖) 2 μ := hF.norm
  have hGn : MemLp (fun z => ‖g z‖) 2 μ := hG.norm
  have hM : Integrable (fun z => ‖f z‖*‖g z‖) μ := hFn.integrable_mul hGn
  have hI : Integrable (fun z => ⟪f z,g z⟫) μ :=
    hM.mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
      (ae_of_all _ fun z => abs_real_inner_le_norm _ _)
  refine ⟨hI,?_⟩
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have ht : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa only [ht] using hF
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa only [ht] using hG
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  calc
    _ ≤ ∫ z, ‖⟪f z,g z⟫‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖f z‖*‖g z‖ ∂μ := integral_mono hI.norm hM (fun _ => abs_real_inner_le_norm _ _)
    _ ≤ _ := h

theorem inner_pair_of_adjoint_energy (μ : Measure Ω) (f g : Ω → E) (B : ℝ)
    (hF : MemLp f 2 μ) (hGm : AEStronglyMeasurable g μ)
    (hGI : Integrable (fun z => ‖g z‖^2) μ)
    (hB : (∫ z, ‖g z‖^2 ∂μ) ≤ B) :
    Integrable (fun z => ⟪f z,g z⟫) μ ∧
    |∫ z, ⟪f z,g z⟫ ∂μ| ≤ √(∫ z, ‖f z‖^2 ∂μ)*√B := by
  obtain ⟨hI,hP⟩ := inner_pair_energy μ f g hF ((memLp_two_iff_integrable_sq_norm hGm).mpr hGI)
  exact ⟨hI,hP.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hB) (sqrt_nonneg _))⟩

end
end ColdStartV13.VisitAdjointHilbertPair

