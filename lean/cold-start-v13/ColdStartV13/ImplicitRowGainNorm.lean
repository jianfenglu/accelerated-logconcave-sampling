import ColdStartV13.ImplicitRowGainKernel

/-!
# Exact operator norm for a finite sum of signed gain-prefix rows
-/

namespace ColdStartV13.ImplicitRowGainNorm

open Finset Set MeasureTheory
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open scoped Topology

noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

omit [Fintype J] in
theorem pathScalarMul_norm (g : C(UnitInterval,ℝ)) :
    ‖pathScalarMul (E:=E) g‖≤‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- This is the same gain-weighted absolute row bound that
appears for the exact kernel, not an extra discretization loss. -/
theorem gainOperator_norm_le (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ)
    (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume) :
    ‖gainOperator (E:=E) g A hA‖ ≤
      ∑ j,‖g j‖ * ∫ t in Icc (0:ℝ) 1,|A j t| := by
  unfold gainOperator
  refine (norm_sum_le univ (fun j=>(pathScalarMul (E:=E) (g j)).comp (prefixCLM (A j) (hA j)))).trans ?_
  apply sum_le_sum
  intro j _
  exact ((pathScalarMul (E:=E) (g j)).opNorm_comp_le (prefixCLM (E:=E) (A j) (hA j))).trans
    (mul_le_mul (pathScalarMul_norm (E:=E) (g j)) (prefixCLM_norm (E:=E) (A j) (hA j))
      (norm_nonneg _) (norm_nonneg _))

end
end ColdStartV13.ImplicitRowGainNorm
