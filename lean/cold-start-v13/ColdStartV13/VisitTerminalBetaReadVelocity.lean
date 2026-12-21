import ColdStartV13.VisitTerminalDoubleLossEnergy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace ColdStartV13.VisitTerminalBetaReadVelocity
open MeasureTheory Real ContinuousLinearMap
open ColdStartV13.VisitTerminalRankLift
noncomputable section
variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonfresh component of the literal terminal observation
O_{1/p}: b(e+(1/p)d₀)=b e+(b⁻¹-b)d₀, where b=β(p).
The omitted fresh row has zero relative score before conditioning. -/
def row (e d₀ : B) (b : ℝ) : B := b • e+(b⁻¹-b) • d₀

theorem gain_mul_inv {p : ℝ} (hp : 0<p) :
    gain p * p⁻¹ = (gain p)⁻¹ - gain p := by
  have hb : 0<gain p := sqrt_pos.mpr (div_pos hp (by linarith))
  have hs : (gain p)^2=p/(1+p) := by
    exact sq_sqrt (div_nonneg hp.le (by linarith : 0≤1+p))
  have ht : (1+p)*(gain p)^2=p := by
    rw [hs,mul_div_cancel₀ (a:=p) (by linarith : 1+p≠0)]
  apply mul_left_cancel₀ hb.ne'
  rw [mul_sub,mul_inv_cancel₀ hb.ne']
  calc
    gain p * (gain p*p⁻¹) = (gain p)^2*p⁻¹ := by ring
    _ = 1-(gain p)^2 := by
      apply mul_right_cancel₀ hp.ne'
      field_simp [hp.ne']
      nlinarith [ht]
    _ = 1-gain p*gain p := by rw [pow_two]

theorem scheduled_coefficient (e d₀ : B) {p : ℝ} (hp : 0<p) :
    row e d₀ (gain p) = gain p • (e+p⁻¹ • d₀) := by
  rw [row,smul_add,smul_smul, gain_mul_inv hp]

theorem row_derivative (e d₀ : B) {b : ℝ} (hb : b≠0) :
    HasDerivAt (row e d₀) (e-(1+(b^2)⁻¹) • d₀) b := by
  have hi : HasDerivAt (fun t : ℝ=>t⁻¹) (-(b^2)⁻¹) b := hasDerivAt_inv hb
  have h₁ := (hasDerivAt_id b).smul_const e
  have h₂ := (hi.sub (hasDerivAt_id b)).smul_const d₀
  convert h₁.add h₂ using 1
  · rfl
  · have hx : -((b^2)⁻¹)-1=-(1+(b^2)⁻¹) := by ring
    simp only [one_smul,hx,neg_smul,sub_eq_add_neg]

/-- Fix the actual p observation during this conditional expectation.
The first branch uses the true zβ projection, by the tower from the
native noisy lift. This algebra does not replace that tower by a
fresh arbitrary mean or identify w₁ without the true score port. -/
theorem projected_slope (P : B→L[ℝ]E) (e d₀ z₁ : B) (b : ℝ) (hb : b≠0)
    (he : e=z₁+d₀) :
    P (e-(1+(b^2)⁻¹) • d₀) = (2:ℝ) • P z₁-b⁻¹ • P (row e d₀ b) := by
  subst e
  have hb₂ : b⁻¹ * b⁻¹ = (b^2)⁻¹ := by rw [←pow_two,inv_pow]
  have hcoef : b⁻¹*(b⁻¹-b)=(b^2)⁻¹-1 := by rw [mul_sub,inv_mul_cancel₀ hb,hb₂]
  simp only [row,map_add,map_sub,map_smul,smul_add,smul_smul]
  rw [inv_mul_cancel₀ hb,hcoef,one_smul]
  module

end
end ColdStartV13.VisitTerminalBetaReadVelocity
#print axioms ColdStartV13.VisitTerminalBetaReadVelocity.scheduled_coefficient
#print axioms ColdStartV13.VisitTerminalBetaReadVelocity.row_derivative
#print axioms ColdStartV13.VisitTerminalBetaReadVelocity.projected_slope
