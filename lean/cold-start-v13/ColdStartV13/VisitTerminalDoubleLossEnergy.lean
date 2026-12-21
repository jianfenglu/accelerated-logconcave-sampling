import ColdStartV13.VisitTerminalRankLift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.VisitTerminalDoubleLossEnergy
open MeasureTheory Real
open ColdStartV13.VisitTerminalRankLift
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conversion of the literal Gaussian gain to precision. This is
the factor 2(1+p)^2 in the two physical entropy losses. -/
theorem gain_derivative {p : ℝ} (hp : 0<p) :
    HasDerivAt gain ((2*(1+p)^2*gain p)⁻¹) p := by
  have ht : 0<1+p := by linarith
  have hq : 0<p/(1+p) := div_pos hp ht
  have hden := (hasDerivAt_id p).const_add (1:ℝ)
  have hdiv := (hasDerivAt_id p).div hden ht.ne'
  have hs := (Real.hasDerivAt_sqrt hq.ne').comp p hdiv
  have hF : 0<gain p := Real.sqrt_pos.mpr hq
  convert hs using 1
  · rfl
  · dsimp [gain]
    field_simp [ht.ne', (Real.sqrt_pos.mpr hq).ne']; ring

/-- The two de Bruijn derivatives share the same physical gain β.
Convert once, without replacing either projected conditional
momentum score by an independently chosen version. -/
theorem precision_scale {D : ℝ→ℝ} {p δ : ℝ}
    (hp : 0<p) (hD : HasDerivAt D δ (gain p)) :
    2*(1+p)^2*deriv (D ∘ gain) p=δ/gain p := by
  have hβ : 0<gain p := by
    apply Real.sqrt_pos.mpr
    exact div_pos hp (by linarith)
  have ht : 0<1+p := by linarith
  rw [(hD.comp p (gain_derivative hp)).deriv]
  field_simp [ht.ne',hβ.ne']

/-- The genuine projected score difference on (x,O₀) consumes the
second precision derivative. This is the elementary integral
orthogonal decomposition, with the original conditional
orthogonality stated explicitly at the source. -/
theorem projected_square (μ : Measure Ω) (w W : Ω→E)
    (hw₀ : Integrable (fun y=>‖w y-W y‖^2) μ)
    (hW : Integrable (fun y=>‖W y‖^2) μ)
    (h : Integrable (fun y=>inner ℝ (w y-W y) (W y)) μ)
    (horth : (∫ y,inner ℝ (w y-W y) (W y) ∂μ)=0) :
    (∫ y,‖w y‖^2 ∂μ)=(∫ y,‖w y-W y‖^2 ∂μ)+(∫ y,‖W y‖^2 ∂μ) := by
  have he : (fun y=>‖w y‖^2) =
      (fun y=>‖w y-W y‖^2+‖W y‖^2+2*inner ℝ (w y-W y) (W y)) := by
    funext y
    have hh := norm_add_sq_real (w y-W y) (W y)
    rw [sub_add_cancel] at hh
    linarith
  have hA := integral_add (hw₀.add hW) (h.const_mul 2)
  change (∫ y,‖w y-W y‖^2+‖W y‖^2+2*inner ℝ (w y-W y) (W y) ∂μ)=_ at hA
  rw [he,hA]
  simp only [Pi.add_apply]
  have hB := integral_add hw₀ hW
  change (∫ y,‖w y-W y‖^2+‖W y‖^2 ∂μ)=_ at hB
  rw [hB,integral_const_mul,horth,mul_zero,add_zero]

/-- With both de Bruijn derivatives placed on their original
physical sides, the mixed cross term has the exact two nonnegative
square representation used at the precision-window boundary. -/
theorem double_square (μ : Measure Ω) (z w₁ w₀ wₓ : Ω→E) {β : ℝ} (hβ : 0<β)
    (hz : Integrable (fun y=>‖z y‖^2) μ)
    (h1 : Integrable (fun y=>‖w₁ y‖^2) μ)
    (hcross : Integrable (fun y=>inner ℝ (z y) (w₁ y)) μ)
    (h0 : Integrable (fun y=>‖w₀ y-wₓ y‖^2) μ)
    (hx : Integrable (fun y=>‖wₓ y‖^2) μ)
    (hproj : Integrable (fun y=>inner ℝ (w₀ y-wₓ y) (wₓ y)) μ)
    (horth : (∫ y,inner ℝ (w₀ y-wₓ y) (wₓ y) ∂μ)=0) :
    (∫ y,‖z y‖^2 ∂μ)-2*β⁻¹*(∫ y,inner ℝ (z y) (w₁ y) ∂μ)+
      β⁻¹^2*((∫ y,‖w₁ y‖^2 ∂μ)+(∫ y,‖w₀ y‖^2 ∂μ)-(∫ y,‖wₓ y‖^2 ∂μ)) =
      (∫ y,‖z y-β⁻¹ • w₁ y‖^2 ∂μ)+β⁻¹^2*(∫ y,‖w₀ y-wₓ y‖^2 ∂μ) := by
  have hq : (fun y=>‖z y-β⁻¹ • w₁ y‖^2) =
      (fun y=>‖z y‖^2+β⁻¹^2*‖w₁ y‖^2-2*β⁻¹*inner ℝ (z y) (w₁ y)) := by
    funext y
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hβ.le),
      mul_pow,inner_smul_right]
    ring
  have hA := integral_sub (hz.add (h1.const_mul (β⁻¹^2))) (hcross.const_mul (2*β⁻¹))
  change (∫ y,‖z y‖^2+β⁻¹^2*‖w₁ y‖^2-2*β⁻¹*inner ℝ (z y) (w₁ y) ∂μ)=_ at hA
  have hB := integral_add hz (h1.const_mul (β⁻¹^2))
  change (∫ y,‖z y‖^2+β⁻¹^2*‖w₁ y‖^2 ∂μ)=_ at hB
  rw [hq,hA]
  simp only [Pi.add_apply]
  rw [hB,integral_const_mul,integral_const_mul,projected_square μ w₀ wₓ h0 hx hproj horth]
  ring

#print axioms gain_derivative
#print axioms precision_scale
#print axioms double_square
end
end ColdStartV13.VisitTerminalDoubleLossEnergy
