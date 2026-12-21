import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted tested-Hessian control for an integral row

The weighted Gram Cauchy--Schwarz in Appendix A does not need a
finite row. This verifies its integral version on the exact signed
row kernel and an arbitrary Bochner-integrable tested tensor.
-/

namespace ColdStartV13.ImplicitRowIntegralTest

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Dimension-free integral weighted Cauchy--Schwarz, with
integrability of the actual weighted square-root integrand. -/
theorem integral_weighted_sqrt (w Q : Ω→ℝ)
    (hw : ∀ᵐ x ∂μ,0≤w x) (hQ : ∀ᵐ x ∂μ,0≤Q x)
    (hQm : AEMeasurable Q μ) (hW : Integrable w μ) (hWQ : Integrable (fun x=>w x*Q x) μ) :
    Integrable (fun x=>w x*Real.sqrt (Q x)) μ ∧
      (∫ x,w x*Real.sqrt (Q x) ∂μ) ≤
        Real.sqrt (∫ x,w x ∂μ)*Real.sqrt (∫ x,w x*Q x ∂μ) := by
  let f := fun x=>Real.sqrt (w x)
  let g := fun x=>Real.sqrt (w x)*Real.sqrt (Q x)
  have hfm : AEStronglyMeasurable f μ := hW.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := hfm.mul hQm.sqrt.aestronglyMeasurable
  have hf2 : (fun x=>f x^2)=ᵐ[μ] w := by
    filter_upwards [hw] with x hx
    exact Real.sq_sqrt hx
  have hg2 : (fun x=>g x^2)=ᵐ[μ] (fun x=>w x*Q x) := by
    filter_upwards [hw,hQ] with x h₁ h₂
    simp [g,mul_pow,Real.sq_sqrt h₁,Real.sq_sqrt h₂]
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm).mpr (hW.congr hf2.symm)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).mpr (hWQ.congr hg2.symm)
  have hfg : (fun x=>f x*g x)=ᵐ[μ] (fun x=>w x*Real.sqrt (Q x)) := by
    filter_upwards [hw] with x hx
    simp [f,g,← mul_assoc,← pow_two,Real.sq_sqrt hx]
  have hfn : 0≤ᵐ[μ] f := Eventually.of_forall (fun _=>Real.sqrt_nonneg _)
  have hgn : 0≤ᵐ[μ] g := Eventually.of_forall (fun _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hfn hgn
    (by simpa using hf) (by simpa using hg)
  refine ⟨(hf.integrable_mul hg).congr hfg,?_⟩
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at he
  rwa [integral_congr_ae hfg,integral_congr_ae hf2,integral_congr_ae hg2] at he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The actual signed integral row preserves the tested cap against
the weighted quadratic budget, with no factor from the continuum
labels or the finite tensor dimension. -/
theorem integral_row_test_bound (A Q : Ω→ℝ) (T : Ω→E)
    {L H c : ℝ}
    (hL : 0≤L) (_hH : 0≤H) (hc : 0≤c)
    (hQ : ∀ᵐ x ∂μ,0≤Q x) (hQm : AEMeasurable Q μ)
    (hA : Integrable (fun x=>|A x|) μ) (hAQ : Integrable (fun x=>|A x| *Q x) μ)
    (hInt : Integrable (fun x=>A x • T x) μ)
    (hW : (∫ x,|A x| ∂μ)≤L) (hR : (∫ x,|A x| *Q x ∂μ)≤L*H)
    (hT : ∀ᵐ x ∂μ,‖T x‖≤c*Real.sqrt (Q x)) :
    ‖∫ x,A x • T x ∂μ‖≤c*L*Real.sqrt H := by
  have ha : ∀ᵐ x ∂μ,0≤|A x| := Eventually.of_forall (fun _=>abs_nonneg _)
  obtain ⟨hi,hs⟩ := integral_weighted_sqrt (fun x=>|A x|) Q ha hQ hQm hA hAQ
  have hb : (∫ x,|A x| *Real.sqrt (Q x) ∂μ)≤L*Real.sqrt H := by
    refine hs.trans ?_
    calc
      _ ≤ Real.sqrt L*Real.sqrt (L*H) :=
        mul_le_mul (Real.sqrt_le_sqrt hW) (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hL,← mul_assoc,← pow_two,Real.sq_sqrt hL]
  calc
    _ ≤ ∫ x,‖A x • T x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x,c*(|A x| *Real.sqrt (Q x)) ∂μ := by
      apply integral_mono_ae hInt.norm (hi.const_mul c)
      filter_upwards [hT] with x hx
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (by ring)
    _ = c*(∫ x,|A x| *Real.sqrt (Q x) ∂μ) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring)

end
end ColdStartV13.ImplicitRowIntegralTest
