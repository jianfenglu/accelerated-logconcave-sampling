import ColdStartV13.VisitTerminalProjectionEntropyDeriv
import ColdStartV13.VisitTerminalProjectionCompactTime

namespace ColdStartV13.VisitTerminalProjectionShearClock

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

abbrev L := Lp E 2 μ
local notation "I" => inner ℝ

/-- Pull the projected shear velocity back to the actual joint
(Y,N,O₀) law. The exact row (u_N-c u_x) is the momentum score
paired with the original retained perturbation, not an absolute
surrogate momentum density. -/
theorem shear_rate (hm : m₀≤m) (H₀ Hₓ : ℝ→ℝ) (s c b : ℝ)
    (u₀ uₙ w₀ uₓ wₓ gY gN gO : L (E:=E) (μ:=μ))
    (huₓ : condExpL2 E ℝ hm uₓ=uₓ) (hwₓ : condExpL2 E ℝ hm wₓ=wₓ)
    (h₀ : HasDerivAt H₀ (I u₀ ((c/b) • w₀+gY)+I uₙ gN+I w₀ gO) s)
    (hₓ : HasDerivAt Hₓ
      (I uₓ ((c/b) • wₓ+(condExpL2 E ℝ hm (gY+c • gN) : L (E:=E) (μ:=μ)))+
        I wₓ (condExpL2 E ℝ hm gO : L (E:=E) (μ:=μ))) s) :
    HasDerivAt (H₀-Hₓ)
      ((c/b)*(I u₀ w₀-I uₓ wₓ)+I (u₀-uₓ) gY+I (uₙ-c • uₓ) gN+
        I (w₀-wₓ) gO) s := by
  have h := h₀.sub hₓ
  have hu (z : L (E:=E) (μ:=μ)) : I uₓ (condExpL2 E ℝ hm z)=I uₓ z := by
    rw [←inner_condExpL2_left_eq_right hm,huₓ]
  have hw (z : L (E:=E) (μ:=μ)) : I wₓ (condExpL2 E ℝ hm z)=I wₓ z := by
    rw [←inner_condExpL2_left_eq_right hm,hwₓ]
  convert h using 1
  simp only [inner_add_right]
  rw [hu,hw]
  simp only [inner_add_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  ring

omit [CompleteSpace E] in
/-- The paired complement error is controlled on the *same* true
three-score array; no separate conditional-law constants enter. -/
theorem error_norm (u₀ uₙ w₀ uₓ wₓ gY gN gO : L (E:=E) (μ:=μ)) (c : ℝ) :
    |I (u₀-uₓ) gY+I (uₙ-c • uₓ) gN+I (w₀-wₓ) gO| ≤
      ‖u₀-uₓ‖*‖gY‖+‖uₙ-c • uₓ‖*‖gN‖+‖w₀-wₓ‖*‖gO‖ := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (abs_real_inner_le_norm _ _))
  exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)

#print axioms shear_rate
#print axioms error_norm
end
end ColdStartV13.VisitTerminalProjectionShearClock
