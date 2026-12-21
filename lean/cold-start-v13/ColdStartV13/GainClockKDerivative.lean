import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual derivative of k=M adjoint applied to the tested
force gradient, with squared Hilbert--Schmidt budget. -/
namespace ColdStartV13.GainClockKDerivative
open Finset ColdStartV13.GaussianSobolev

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over ℝ the adjoint is a genuine linear isometric operator. -/
def realAdjointCLM : (V ι→L[ℝ]V ι)→L[ℝ](V ι→L[ℝ]V ι) :=
  let A : (V ι→L[ℝ]V ι)→ₗ[ℝ](V ι→L[ℝ]V ι) :=
    { toFun := fun T => T.adjoint
      map_add' := fun S T => map_add ContinuousLinearMap.adjoint S T
      map_smul' := fun a T => by simp [ContinuousLinearMap.adjoint.map_smulₛₗ] }
  A.mkContinuous 1 (fun T => by
    change ‖T.adjoint‖ ≤ 1*‖T‖
    rw [ContinuousLinearMap.adjoint.norm_map,one_mul])

omit [DecidableEq ι] in
theorem derivative_of_adjoint_product (M : V ι→V ι→L[ℝ]V ι) (v : V ι→V ι)
    (w h : V ι) (hM : DifferentiableAt ℝ M w) (hv : DifferentiableAt ℝ v w) :
    fderiv ℝ (fun w=>(M w).adjoint (v w)) w h =
      (M w).adjoint (fderiv ℝ v w h)+(fderiv ℝ M w h).adjoint (v w) := by
  let L : (V ι→L[ℝ]V ι)→L[ℝ](V ι→L[ℝ]V ι) := realAdjointCLM
  have hL : HasFDerivAt (fun T : V ι→L[ℝ]V ι=>T.adjoint) L (M w) := L.hasFDerivAt
  have h0 := (hL.comp w hM.hasFDerivAt).clm_apply hv.hasFDerivAt
  change HasFDerivAt (fun w=>(M w).adjoint (v w)) _ w at h0
  rw [h0.fderiv]
  rfl

set_option maxHeartbeats 650000 in
/-- Pointwise true k derivative, with neither full matrix derivative
nor a dimension factor entering. The final term is the *output*-tested
DM derivative, as opposed to the fixed-input DM term in the drift. -/
theorem derivative_adjoint_product_hs (M : V ι→V ι→L[ℝ]V ι) (v : V ι→V ι)
    (w : V ι) (hM : DifferentiableAt ℝ M w) (hv : DifferentiableAt ℝ v w)
    {a b c : ℝ} (hOp : ‖M w‖≤a)
    (hV : ∑ l,‖fderiv ℝ v w (basisDir l)‖^2 ≤ b^2)
    (hOut : ∑ l,‖(fderiv ℝ M w (basisDir l)).adjoint (v w)‖^2 ≤ c^2) :
    (∑ l,‖fderiv ℝ (fun w=>(M w).adjoint (v w)) w (basisDir l)‖^2) ≤
      2*(a^2*b^2+c^2) := by
  let x := fun l : ι=>fderiv ℝ v w (basisDir l)
  let y := fun l : ι=>(fderiv ℝ M w (basisDir l)).adjoint (v w)
  have ha : ‖(M w).adjoint‖≤a := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hRead (l : ι) : ‖fderiv ℝ (fun w=>(M w).adjoint (v w)) w (basisDir l)‖^2 ≤
      2*(a^2*‖x l‖^2+‖y l‖^2) := by
    rw [derivative_of_adjoint_product M v w (basisDir l) hM hv]
    change ‖(M w).adjoint (x l)+y l‖^2 ≤ _
    have h := ((M w).adjoint.le_opNorm (x l)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    have h' := (norm_add_le ((M w).adjoint (x l)) (y l)).trans (add_le_add h le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans
      (by nlinarith [sq_nonneg (a*‖x l‖-‖y l‖)])
  calc
    _ ≤ ∑ l, 2*(a^2*‖x l‖^2+‖y l‖^2) := sum_le_sum (fun l _=>hRead l)
    _ = 2*(a^2*(∑ l,‖x l‖^2)+(∑ l,‖y l‖^2)) := by rw [← mul_sum,sum_add_distrib,← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hV (sq_nonneg _)) hOut) (by norm_num)

end
end ColdStartV13.GainClockKDerivative
