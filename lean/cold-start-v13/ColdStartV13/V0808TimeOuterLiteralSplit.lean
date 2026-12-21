import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ColdStartV13.StandardAxiomAudit
namespace ColdStartV13.V0808TimeOuterLiteralSplit
noncomputable section

/-- Exact high window square-root receiver expression, with its threshold
and additive floor arbitrary. No monotonicity of functions is assumed. -/
theorem fixed (q e v F W U H : ℝ) (hv : 10≤v) (hW : 0≤W) (h : W+U≤H) :
    (20/9:ℝ)*Real.sqrt F*
      (Real.sqrt (100*((4*v^2)*(W+4*v^2*U)+((q^2+2)*U+e)))+
        Real.sqrt ((q^2+2)*U+e)) ≤
    (20/9:ℝ)*Real.sqrt F*
      (Real.sqrt (100*((4*v^2)*(0+4*v^2*H)+((q^2+2)*H+e)))+
        Real.sqrt ((q^2+2)*H+e)) := by
  have hp : 1≤4*v^2 := by nlinarith only [hv,sq_nonneg (v-10)]
  have hn : 0≤4*v^2 := zero_le_one.trans hp
  have hu := (le_add_of_nonneg_left hW).trans h
  have hh : (4*v^2)*(W+4*v^2*U) ≤ (4*v^2)*(0+4*v^2*H) := by
    rw [zero_add]
    apply mul_le_mul_of_nonneg_left _ hn
    calc
      W+4*v^2*U ≤ (4*v^2)*W+4*v^2*U :=
        add_le_add (le_mul_of_one_le_left hW hp) le_rfl
      _ = (4*v^2)*(W+U) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h hn
  have hq : (q^2+2)*U+e ≤ (q^2+2)*H+e :=
    add_le_add (mul_le_mul_of_nonneg_left hu (show 0≤q^2+2 by positivity)) le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (add_le_add hh hq) (by norm_num : 0≤(100:ℝ))))
      (Real.sqrt_le_sqrt hq)
end
end ColdStartV13.V0808TimeOuterLiteralSplit
#assert_standard_axioms ColdStartV13.V0808TimeOuterLiteralSplit.fixed
