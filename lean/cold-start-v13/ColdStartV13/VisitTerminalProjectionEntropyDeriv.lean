import ColdStartV13.VisitTerminalDoubleLossEnergy
import ColdStartV13.VisitTerminalProjectionPairPrice
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitTerminalProjectionEntropyDeriv

open MeasureTheory
open ColdStartV13.VisitTerminalProjectionPairPrice ColdStartV13.VisitTerminalDoubleLossEnergy
open ColdStartV13.VisitTerminalRankLift
open scoped RealInnerProductSpace
noncomputable section

variable {Ω E : Type*} {m₁ m₂ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pull the true projected momentum velocity back once before taking
the entropy difference. The same actual native marks give both
squares, so no sign bound is used on cross terms. -/
theorem gain_loss (hm₁ : m₁≤m) (hm₂ : m₂≤m) (Hlift Hrow Hkeep Hshear : ℝ→ℝ)
    {b : ℝ} (hb : 0<b)
    (z w₁ w₀ wₓ : Lp E 2 μ)
    (hw₁ : condExpL2 E ℝ hm₁ w₁=w₁)
    (hw₀ : condExpL2 E ℝ hm₂ w₀=wₓ) (hwₓ : condExpL2 E ℝ hm₂ wₓ=wₓ)
    (hLift : HasDerivAt Hlift (b*‖z‖^2) b)
    (hRow : HasDerivAt Hrow
      (inner ℝ ((2:ℝ) • (condExpL2 E ℝ hm₁ z : Lp E 2 μ)-b⁻¹ • w₁) w₁) b)
    (hKeep : HasDerivAt Hkeep (b⁻¹*‖w₀‖^2) b)
    (hShear : HasDerivAt Hshear (b⁻¹*‖wₓ‖^2) b) :
    HasDerivAt (Hlift-Hrow+(Hkeep-Hshear))
      (b*‖z-b⁻¹ • w₁‖^2+b⁻¹*‖w₀-wₓ‖^2) b := by
  have h := (hLift.sub hRow).add (hKeep.sub hShear)
  have hCross := inner_condExpL2_left_eq_right (𝕜:=ℝ) (f:=z) (g:=w₁) hm₁
  rw [hw₁] at hCross
  have hD := projected_defect_squared hm₂ w₀ wₓ hw₀ hwₓ
  convert h using 1
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hCross,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,hD,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
    real_inner_smul_right]
  field_simp [hb.ne']
  ring

theorem precision_loss (hm₁ : m₁≤m) (hm₂ : m₂≤m) (Hlift Hrow Hkeep Hshear : ℝ→ℝ)
    {p : ℝ} (hp : 0<p)
    (z w₁ w₀ wₓ : Lp E 2 μ)
    (hw₁ : condExpL2 E ℝ hm₁ w₁=w₁)
    (hw₀ : condExpL2 E ℝ hm₂ w₀=wₓ) (hwₓ : condExpL2 E ℝ hm₂ wₓ=wₓ)
    (hLift : HasDerivAt Hlift (gain p*‖z‖^2) (gain p))
    (hRow : HasDerivAt Hrow
      (inner ℝ ((2:ℝ) • (condExpL2 E ℝ hm₁ z : Lp E 2 μ)-(gain p)⁻¹ • w₁) w₁) (gain p))
    (hKeep : HasDerivAt Hkeep ((gain p)⁻¹*‖w₀‖^2) (gain p))
    (hShear : HasDerivAt Hshear ((gain p)⁻¹*‖wₓ‖^2) (gain p)) :
    2*(1+p)^2*deriv ((Hlift-Hrow+(Hkeep-Hshear)) ∘ gain) p =
      ‖z-(gain p)⁻¹ • w₁‖^2+(gain p)⁻¹^2*‖w₀-wₓ‖^2 := by
  have hb : 0<gain p := Real.sqrt_pos.mpr (div_pos hp (by linarith))
  rw [precision_scale hp (gain_loss hm₁ hm₂ Hlift Hrow Hkeep Hshear hb z w₁ w₀ wₓ
    hw₁ hw₀ hwₓ hLift hRow hKeep hShear)]
  field_simp [hb.ne']

#print axioms precision_loss
end
end ColdStartV13.VisitTerminalProjectionEntropyDeriv
