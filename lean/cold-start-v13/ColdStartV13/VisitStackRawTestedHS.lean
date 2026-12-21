import ColdStartV13.VisitCoefficientMatrixTests
import ColdStartV13.VisitStackTestedHilbertPrice

namespace ColdStartV13.VisitStackRawTestedHS
open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientMatrixTests ColdStartV13.VisitGramGeometry
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitStackTestedHilbertPrice
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSlots
noncomputable section
variable {I : Type} {X : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
set_option maxHeartbeats 350000

/-- Expose the energy of the second derivative as one actual linear
map. The derivative coordinate is summed in Hilbert–Schmidt, while
the input is the single manuscript Hessian test (w). -/
theorem hsq_matrix_coordinates (F : W→Op) (x w : W) :
    hsSq (EuclideanSpace.basisFun I ℝ) ((ContinuousLinearMap.apply ℝ W w).comp (fderiv ℝ F x)) =
      ∑ k : I,∑ i : I,((fderiv ℝ F x (basisDir k) w) i)^2 := by
  unfold hsSq
  apply Finset.sum_congr rfl
  intro k _
  rw [EuclideanSpace.real_norm_sq_eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    EuclideanSpace.basisFun_apply]
  rfl

theorem hsq_raw_test (F : W→Op) (x w : W) (H : (I→ℝ)→ℝ) (p t : ℝ)
    (hb : Bound (b1 F x) H p t) :
    hsSq (EuclideanSpace.basisFun I ℝ)
      ((ContinuousLinearMap.apply ℝ W w).comp (fderiv ℝ F x)) ≤ t^2*(H w)^2 := by
  rw [hsq_matrix_coordinates]
  have key := (input_jet_HS F x w).trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb.2 i1 w) 2)
  change (∑ k : I,∑ i : I,((fderiv ℝ F x (basisDir k) w) i)^2) ≤ _ at key
  simpa only [mul_pow] using key

/-- Freezing the observed array uses the genuine fixed-fibre
derivative (C:u↦(u,∂Au)). With any physical radius (r), its
Hilbert–Schmidt cost is obtained without a position dimension factor. -/
theorem fixed_fibre_hs {S : Type*} [Fintype S] (e : OrthonormalBasis S ℝ X)
    (F : W→Op) (x w : W) (H : (I→ℝ)→ℝ) (p t r : ℝ)
    (hb : Bound (b1 F x) H p t) (C : X→L[ℝ]W) :
    hsSq e (r • (((ContinuousLinearMap.apply ℝ W w).comp (fderiv ℝ F x)).comp C)) ≤
      r^2*‖C‖^2*t^2*(H w)^2 := by
  let J := (ContinuousLinearMap.apply ℝ W w).comp (fderiv ℝ F x)
  have hJ := hsq_raw_test F x w H p t hb
  have hC := hs_comp_right e (EuclideanSpace.basisFun I ℝ) J C
  have hs (D : X→L[ℝ]W) : hsSq e (r • D)=r^2*hsSq e D := by
    unfold hsSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change hsSq e (r • J.comp C)≤_
  rw [hs]
  calc
    _ ≤ r^2*(‖C‖^2*hsSq (EuclideanSpace.basisFun I ℝ) J) :=
      mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    _ ≤ r^2*(‖C‖^2*(t^2*(H w)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

#print axioms hsq_raw_test
#print axioms fixed_fibre_hs
end
end ColdStartV13.VisitStackRawTestedHS
