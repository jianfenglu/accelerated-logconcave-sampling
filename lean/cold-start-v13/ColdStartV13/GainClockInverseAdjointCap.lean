import ColdStartV13.GainClockInverseVariation
import ColdStartV13.ImplicitRowLinearSplit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The complementary output-tested DM energy needed in Dk:
differentiate M adjoint only after applying the fixed output test. -/
namespace ColdStartV13.GainClockInverseAdjointCap
open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.GainClockInverseVariation
open scoped InnerProduct

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 900000 in
/-- Output-tested inverse variation. Both endpoint Hessian caps
are after applying one vector, not full ambient HS. -/
theorem inverse_variation_adjoint_hs (J I C M : V ι→V ι→L[ℝ]V ι) (w z : V ι)
    (hJ : DifferentiableAt ℝ J w) (hC : DifferentiableAt ℝ C w)
    (hM : DifferentiableAt ℝ M w)
    (hJM : ∀ p,(J p).comp (M p) = -C p)
    (hIJ : (I w).comp (J w) = ContinuousLinearMap.id ℝ (V ι))
    {a b d e : ℝ} (hI : ‖I w‖≤a) (hB : ‖M w‖≤b)
    (hD : ∑ l, ‖(ContinuousLinearMap.adjoint (fderiv ℝ C w (basisDir l))) ((ContinuousLinearMap.adjoint (I w)) z)‖^2 ≤ d^2*‖(ContinuousLinearMap.adjoint (I w)) z‖^2)
    (hE : ∑ l, ‖(ContinuousLinearMap.adjoint (fderiv ℝ J w (basisDir l))) ((ContinuousLinearMap.adjoint (I w)) z)‖^2 ≤ e^2*‖(ContinuousLinearMap.adjoint (I w)) z‖^2) :
    (∑ l, ‖(ContinuousLinearMap.adjoint (fderiv ℝ M w (basisDir l))) z‖^2) ≤
      2*a^2*(d^2+e^2*b^2)*‖z‖^2 := by
  let u := (ContinuousLinearMap.adjoint (I w)) z
  let v := fun l : ι=>(ContinuousLinearMap.adjoint (fderiv ℝ M w (basisDir l))) z
  let c := fun l : ι=>(ContinuousLinearMap.adjoint (fderiv ℝ C w (basisDir l))) u
  let j := fun l : ι=>(ContinuousLinearMap.adjoint (fderiv ℝ J w (basisDir l))) u
  have hRead (l : ι) : v l=-(c l+(ContinuousLinearMap.adjoint (M w)) (j l)) := by
    have hId : fderiv ℝ M w (basisDir l) =
        -((I w).comp (fderiv ℝ C w (basisDir l) +
          (fderiv ℝ J w (basisDir l)).comp (M w))) := by
      apply ContinuousLinearMap.ext
      intro y
      exact variation_derivative_from_left_inverse J I C M w (basisDir l) y hJ hM hC hJM hIJ
    change (ContinuousLinearMap.adjoint (fderiv ℝ M w (basisDir l))) z = _
    rw [hId,map_neg,ContinuousLinearMap.adjoint_comp,map_add,ContinuousLinearMap.adjoint_comp]
    rfl
  have hJop : ‖(ContinuousLinearMap.adjoint (M w))‖≤b := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hB
  have hNorm (l : ι) : ‖v l‖≤‖c l‖+b*‖j l‖ := by
    rw [hRead,norm_neg]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (((ContinuousLinearMap.adjoint (M w))).le_opNorm (j l) |>.trans (mul_le_mul_of_nonneg_right hJop (norm_nonneg _))))
  have hNormSq (l : ι) : ‖v l‖^2≤2*(‖c l‖^2+b^2*‖j l‖^2) := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (hNorm l) 2).trans
      (by nlinarith [sq_nonneg (‖c l‖-b*‖j l‖)])
  have hIo : ‖(ContinuousLinearMap.adjoint (I w))‖≤a := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hI
  have h1 : ‖u‖≤a*‖z‖ :=
    (((ContinuousLinearMap.adjoint (I w))).le_opNorm z).trans (mul_le_mul_of_nonneg_right hIo (norm_nonneg _))
  have h1' : ‖u‖^2≤a^2*‖z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  change (∑ l, ‖v l‖^2) ≤ _
  have hD' : (∑ l,‖c l‖^2)≤d^2*(a^2*‖z‖^2) :=
    hD.trans (mul_le_mul_of_nonneg_left h1' (sq_nonneg _))
  have hE' : (∑ l,‖j l‖^2)≤e^2*(a^2*‖z‖^2) :=
    hE.trans (mul_le_mul_of_nonneg_left h1' (sq_nonneg _))
  calc
    _ ≤ ∑ l, 2*(‖c l‖^2+b^2*‖j l‖^2) := sum_le_sum (fun l _=>hNormSq l)
    _ = 2*((∑ l,‖c l‖^2)+b^2*(∑ l,‖j l‖^2)) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
    _ ≤ 2*(d^2*(a^2*‖z‖^2)+b^2*(e^2*(a^2*‖z‖^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hD' (mul_le_mul_of_nonneg_left hE' (sq_nonneg _)))
        (by norm_num)
    _ = _ := by ring

end
end ColdStartV13.GainClockInverseAdjointCap
