import ColdStartV13.VisitTerminalDoubleLossEnergy
import ColdStartV13.VisitTerminalProjectionPairPrice

namespace ColdStartV13.VisitTerminalDoubleProjectionClock
open MeasureTheory Real
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalDoubleLossEnergy
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact shared precision derivative for the two projection entropy
losses. The two input derivatives are their physical gain derivatives,
and the single orthogonality hypothesis is the retained projected
normal-score identity. There is no independence premise on the marks. -/
theorem precision_rate (μ : Measure Ω) (D₁ D₂ : ℝ→ℝ) {p : ℝ} (hp : 0<p)
    (z w₁ w₀ wₓ : Ω→E)
    (h₁ : HasDerivAt D₁
      (gain p*(∫ y,‖z y‖^2 ∂μ)-2*(∫ y,inner ℝ (z y) (w₁ y) ∂μ)+
        (gain p)⁻¹*(∫ y,‖w₁ y‖^2 ∂μ)) (gain p))
    (h₂ : HasDerivAt D₂ ((gain p)⁻¹*((∫ y,‖w₀ y‖^2 ∂μ)-(∫ y,‖wₓ y‖^2 ∂μ))) (gain p))
    (hz : Integrable (fun y=>‖z y‖^2) μ)
    (h1 : Integrable (fun y=>‖w₁ y‖^2) μ)
    (hcross : Integrable (fun y=>inner ℝ (z y) (w₁ y)) μ)
    (h0 : Integrable (fun y=>‖w₀ y-wₓ y‖^2) μ)
    (hx : Integrable (fun y=>‖wₓ y‖^2) μ)
    (hproj : Integrable (fun y=>inner ℝ (w₀ y-wₓ y) (wₓ y)) μ)
    (horth : (∫ y,inner ℝ (w₀ y-wₓ y) (wₓ y) ∂μ)=0) :
    2*(1+p)^2*deriv ((D₁+D₂) ∘ gain) p =
      (∫ y,‖z y-(gain p)⁻¹ • w₁ y‖^2 ∂μ)+
        (gain p)⁻¹^2*(∫ y,‖w₀ y-wₓ y‖^2 ∂μ) := by
  let β := gain p
  have hβ : 0<β := Real.sqrt_pos.mpr (div_pos hp (by linarith))
  rw [precision_scale hp (h₁.add h₂)]
  refine Eq.trans ?_ (double_square μ z w₁ w₀ wₓ hβ hz h1 hcross h0 hx hproj horth)
  have hG : gain p ≠ 0 := hβ.ne'
  field_simp [hG]
  ring


#print axioms precision_rate
end
end ColdStartV13.VisitTerminalDoubleProjectionClock
