import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.InnerProductSpace.Basic

namespace ColdStartV13.VisitTerminalProjectionPairPrice
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Once the projected momentum mark lies in the actual retained
σ-algebra (which may include precision itself), no L² control of
the discarded position score is needed for this comparison. -/
theorem pairing_error (hm : m≤m₀) (u z w : Lp E 2 μ)
    (hw : condExpL2 E ℝ hm w=w) :
    |inner ℝ u z-inner ℝ (condExpL2 E ℝ hm u : Lp E 2 μ) w|≤‖u‖*‖z-w‖ := by
  rw [inner_condExpL2_left_eq_right hm,hw,←inner_sub_right]
  exact abs_real_inner_le_norm _ _

/-- Orthogonality of one genuine projection converts the conditional
entropy loss derivative into the squared discarded momentum score. -/
theorem projected_defect_squared (hm : m≤m₀) (z w : Lp E 2 μ)
    (hw : condExpL2 E ℝ hm z=w) (hww : condExpL2 E ℝ hm w=w) :
    ‖z-w‖^2=‖z‖^2-‖w‖^2 := by
  have hh := inner_condExpL2_left_eq_right (𝕜:=ℝ) (f:=z) (g:=w) hm
  rw [hw,hww,real_inner_self_eq_norm_sq] at hh
  rw [norm_sub_sq_real,←hh]
  ring

/-- The terminal pair comparison after entropy projection is paid by
the exact momentum defect, not by separately estimating the two
position terms. This works on the joint probability space that
includes precision and both actual Gaussian observations. -/
theorem two_projection_pair (hm : m≤m₀) (u z w₁ w₀ wₓ : Lp E 2 μ)
    (h1 : condExpL2 E ℝ hm w₁=w₁)
    {J : ℝ} (hJ : 0≤J) (hu : ‖u‖^2≤J)
    (hD : ‖z-w₁‖^2+‖w₀-wₓ‖^2≤J) :
    |inner ℝ u z-inner ℝ (condExpL2 E ℝ hm u : Lp E 2 μ) w₁|≤J := by
  have h₁ := pairing_error hm u z w₁ h1
  have hZ : ‖z-w₁‖^2≤J := (le_add_of_nonneg_right (sq_nonneg _)).trans hD
  have hu' : ‖u‖≤Real.sqrt J :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa only [Real.sq_sqrt hJ] using hu)
  have hZ' : ‖z-w₁‖≤Real.sqrt J :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa only [Real.sq_sqrt hJ] using hZ)
  exact h₁.trans ((mul_le_mul hu' hZ' (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (by rw [←pow_two,Real.sq_sqrt hJ]))

#print axioms pairing_error
#print axioms projected_defect_squared
#print axioms two_projection_pair
end
end ColdStartV13.VisitTerminalProjectionPairPrice
