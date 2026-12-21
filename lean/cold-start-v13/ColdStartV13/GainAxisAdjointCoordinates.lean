import ColdStartV13.GaussianSobolev
import ColdStartV13.ImplicitRowLinearSplit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Exact real Euclidean coordinate-to-adjoint energy bridge. -/
namespace ColdStartV13.GainAxisAdjointCoordinates
open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem adjoint_coordinate_sum (A : V ι→L[ℝ]V ι) (z : V ι) (j : ι) :
    A.adjoint z j=∑ i,z i*A (basisDir j) i := by
  calc
    _ = inner ℝ (A.adjoint z) (basisDir j) := by
      simp [basisDir,EuclideanSpace.inner_single_right]
    _ = inner ℝ z (A (basisDir j)) := A.adjoint_inner_left _ _
    _ = _ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

theorem adjoint_coordinate_hs (D : ι→V ι→L[ℝ]V ι) (z : V ι) :
    (∑ l, ‖(D l).adjoint z‖^2) =
      ∑ l,∑ j,(∑ i,z i*D l (basisDir j) i)^2 := by
  apply sum_congr rfl
  intro l _
  rw [← sqrt_energy_eq_norm ((D l).adjoint z),Real.sq_sqrt (energy_nonneg _)]
  simp only [energy,adjoint_coordinate_sum]

end
end ColdStartV13.GainAxisAdjointCoordinates
