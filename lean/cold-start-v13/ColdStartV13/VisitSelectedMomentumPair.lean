import ColdStartV13.VisitShiftedMomentumPair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Apply the shifted momentum Cauchy–Schwarz on the exact
χ-selected precision/row law, and spend the Bochner energies. -/
namespace ColdStartV13.VisitSelectedMomentumPair
open Real MeasureTheory
open ColdStartV13.VisitShiftedMomentumPair
open scoped RealInnerProductSpace ENNReal
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

set_option maxHeartbeats 250000 in
theorem selected_momentum_remainder (μ : Measure Ω) {k : ℝ} (hk : 0 ≤ k)
    {χ : Ω → ℝ} (hχ : Measurable χ) (hB : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (Q : Ω → E →L[ℝ] E) {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hSym : ∀ᵐ x ∂μ, (Q x).IsSymmetric)
    (hLow : ∀ᵐ x ∂μ, ∀ z, -k*‖z‖^2 ≤ ⟪z,Q x z⟫)
    (hMeas : AEStronglyMeasurable (fun x => ⟪f x,Q x (g x)⟫) μ)
    (hFi : Integrable (fun x => shiftedCost k (Q x) (f x)) μ)
    (hGi : Integrable (fun x => shiftedCost k (Q x) (g x)) μ)
    {F G Df Dg : ℝ}
    (hF : (∫ x, ‖f x‖^2 ∂μ) ≤ F)
    (hG : (∫ x, ‖g x‖^2 ∂μ) ≤ G)
    (hAf : (∫ x, χ x*shiftedCost k (Q x) (f x) ∂μ) ≤ (1+k)*F+Df)
    (hAg : (∫ x, χ x*shiftedCost k (Q x) (g x) ∂μ) ≤ (1+k)*G+Dg) :
    (∫ x, χ x * |⟪f x,Q x (g x)⟫| ∂μ) ≤
      √((1+k)*F+Df)*√((1+k)*G+Dg)+k*(√F*√G) := by
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (χ x))
  have hρ : ρ ≤ μ := by
    rw [←withDensity_one (μ:=μ)]
    apply withDensity_mono
    exact ae_of_all _ fun x => by
      change ENNReal.ofReal (χ x) ≤ 1
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hB x).2
  have hNormF : Integrable (fun x => ‖f x‖^2) μ := hf.integrable_norm_pow (p:=2) (by norm_num)
  have hNormG : Integrable (fun x => ‖g x‖^2) μ := hg.integrable_norm_pow (p:=2) (by norm_num)
  have hD : ∀ a : Ω → ℝ, (∫ x, a x ∂ρ) = ∫ x, χ x*a x ∂μ := by
    intro a
    rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (χ x)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hχ.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hB _).1,smul_eq_mul]
  have hNormF' : (∫ x, ‖f x‖^2 ∂ρ) ≤ F :=
    (integral_mono_measure hρ (ae_of_all _ fun _ => sq_nonneg _) hNormF).trans hF
  have hNormG' : (∫ x, ‖g x‖^2 ∂ρ) ≤ G :=
    (integral_mono_measure hρ (ae_of_all _ fun _ => sq_nonneg _) hNormG).trans hG
  have hAf' : (∫ x, shiftedCost k (Q x) (f x) ∂ρ) ≤ (1+k)*F+Df := (hD _).trans_le hAf
  have hAg' : (∫ x, shiftedCost k (Q x) (g x) ∂ρ) ≤ (1+k)*G+Dg := (hD _).trans_le hAg
  have h := (shifted_integral_cross ρ hk Q (hf.mono_measure hρ) (hg.mono_measure hρ)
    (ae_mono hρ hSym) (ae_mono hρ hLow)
    (hMeas.mono_measure hρ) (hFi.mono_measure hρ) (hGi.mono_measure hρ)).2
  rw [←hD]
  exact h.trans (add_le_add
    (mul_le_mul (sqrt_le_sqrt hAf') (sqrt_le_sqrt hAg') (sqrt_nonneg _) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (sqrt_le_sqrt hNormF') (sqrt_le_sqrt hNormG') (sqrt_nonneg _) (sqrt_nonneg _)) hk))

end
end ColdStartV13.VisitSelectedMomentumPair

open ColdStartV13.VisitSelectedMomentumPair
#print axioms selected_momentum_remainder
