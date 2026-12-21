import ColdStartV13.VisitSpectralWeightedTail

/-! Exact negligible error in the final position-adjoint term when the
conditional fourth-moment spectral estimate and raw score moment are
available. -/
namespace ColdStartV13.VisitSpectralAdjointNegligible
open Real MeasureTheory
open ColdStartV13.VisitSpectralWeightedTail
open scoped ENNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem adjoint_negligible {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Ω → ℝ} (hrM : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    {u : Ω → E} (hu : MemLp u 4 μ) (j : E) {b C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hMoment : (∫ x, ‖u x-j‖^4 ∂μ) ≤ (2:ℝ)^(L*C))
    (hTail : (∫⁻ x in {x | b < r x}, ENNReal.ofReal (r x^4) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^(-L*(C+8)))) :
    (∫ x, r x^2*‖u x‖^2 ∂μ) ≤
      (b^2+2)*(∫ x, ‖u x‖^2 ∂μ) + 8*(2:ℝ)^(-4*L) := by
  let δ := (2:ℝ)^(-L*(C+8))
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd1 : √δ ≤ 1 := by
    refine (sqrt_le_sqrt ?_).trans_eq sqrt_one
    dsimp [δ]
    refine rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (by linarith)
  have hS : √δ*√((2:ℝ)^(L*C)) = (2:ℝ)^(-4*L) := by
    dsimp [δ]
    rw [←sqrt_mul (by positivity : 0 ≤ (2:ℝ)^(-L*(C+8))),←rpow_add (by norm_num : 0 < (2:ℝ)),
      sqrt_eq_rpow,←rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  have hW := weighted_tail_centered_of_lintegral hrM hr₀ hu j hd hTail
  refine hW.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => by positivity)
  · calc
      _ ≤ 8*√δ*√((2:ℝ)^(L*C)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt hMoment) (by positivity)
      _ = _ := by rw [mul_assoc,hS]

end
end ColdStartV13.VisitSpectralAdjointNegligible

open ColdStartV13.VisitSpectralAdjointNegligible
#print axioms adjoint_negligible
