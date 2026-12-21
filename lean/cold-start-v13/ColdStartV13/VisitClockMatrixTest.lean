import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic

/-! The upper spectral mark acts as a bounded Borel trace-dual
linear functional on a fixed Frobenius coordinate space. -/
namespace ColdStartV13.VisitClockMatrixTest

open Finset ContinuousLinearMap
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def markFunctional (B : Mat I) : Mat I →L[ℝ] ℝ :=
  ∑ ij : I×I, (B ij) • EuclideanSpace.proj (ij.2,ij.1)

theorem markFunctional_apply (A B : Mat I) :
    markFunctional B A = ∑ ij : I×I, A (ij.2,ij.1)*B ij := by
  unfold markFunctional
  rw [_root_.sum_apply]
  exact sum_congr rfl fun ij _ => mul_comm _ _

theorem markFunctional_continuous : Continuous (markFunctional (I:=I)) := by
  unfold markFunctional
  exact continuous_finsetSum _ fun ij _ =>
    (((EuclideanSpace.proj ij).continuous).smul continuous_const)

theorem markFunctional_norm (B : Mat I) :
    ‖markFunctional B‖ ≤ (Fintype.card I:ℝ)^2*‖B‖ := by
  apply (markFunctional B).opNorm_le_bound (by positivity)
  intro A
  rw [markFunctional_apply]
  calc
    _ ≤ ∑ ij : I×I, ‖A (ij.2,ij.1)*B ij‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I×I, ‖A‖*‖B‖ := sum_le_sum fun ij _ => by
      rw [norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le A (ij.2,ij.1)) (PiLp.norm_apply_le B ij)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,pow_two]
      ring

end
end ColdStartV13.VisitClockMatrixTest
