import ColdStartV13.GainClockInverseVariation
import ColdStartV13.ImplicitRowLinearSplit

/-! Tested Hilbert--Schmidt cap for the actual inverse-variation
Jacobian derivative with no gratuitous full third-order HS norm. -/
namespace ColdStartV13.GainClockInverseHSCap
open Finset ColdStartV13.CumulantMajorant ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.GainClockInverseVariation

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem energy_coord_eq_sq_norm (x : V ι) : energy (fun l=>x l)=‖x‖^2 := by
  rw [← sqrt_energy_eq_norm x,Real.sq_sqrt (energy_nonneg _)]

set_option maxHeartbeats 900000 in
/-- If M=−J⁻¹C, only the two fixed-vector Hessian slices are needed to
control the second-clock DM term. This leaves the actual endpoint
Hessian bounds separate, no full tensor HS bound is assumed. -/
theorem inverse_variation_tested_hs (J I C M : V ι→V ι→L[ℝ]V ι) (w z : V ι)
    (hJ : DifferentiableAt ℝ J w) (hC : DifferentiableAt ℝ C w)
    (hM : DifferentiableAt ℝ M w)
    (hJM : ∀ p,(J p).comp (M p) = -C p)
    (hIJ : (I w).comp (J w) = ContinuousLinearMap.id ℝ (V ι))
    {a b d e : ℝ} (ha : 0≤a) (hI : ‖I w‖≤a) (hB : ‖M w‖≤b)
    (hD : ∑ l, ‖fderiv ℝ C w (basisDir l) z‖^2 ≤ d^2*‖z‖^2)
    (hE : ∑ l, ‖fderiv ℝ J w (basisDir l) (M w z)‖^2 ≤ e^2*‖M w z‖^2) :
    (∑ i, ∑ l, (fderiv ℝ M w (basisDir l) z i)^2) ≤
      2*a^2*(d^2+e^2*b^2)*‖z‖^2 := by
  let v := fun l : ι=>fderiv ℝ M w (basisDir l) z
  let c := fun l : ι=>fderiv ℝ C w (basisDir l) z
  let j := fun l : ι=>fderiv ℝ J w (basisDir l) (M w z)
  have hNorm (l : ι) : ‖v l‖≤a*(‖c l‖+‖j l‖) := by
    change ‖fderiv ℝ M w (basisDir l) z‖≤_
    rw [variation_derivative_from_left_inverse J I C M w (basisDir l) z hJ hM hC hJM hIJ,norm_neg]
    calc
      _ ≤ ‖I w‖ * ‖c l+j l‖ := (I w).le_opNorm _
      _ ≤ a*‖c l+j l‖ := mul_le_mul_of_nonneg_right hI (norm_nonneg _)
      _ ≤ a*(‖c l‖+‖j l‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) ha
  have hNormSq (l : ι) : ‖v l‖^2≤(2*a^2)*(‖c l‖^2+‖j l‖^2) := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (hNorm l) 2).trans
      (by nlinarith [sq_nonneg (a*(‖c l‖-‖j l‖))])
  have h1 : ‖M w z‖ ≤ b*‖z‖ :=
    ((M w).le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have h1' : ‖M w z‖^2≤b^2*‖z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hE' : ∑ l,‖j l‖^2≤e^2*(b^2*‖z‖^2) :=
    hE.trans (mul_le_mul_of_nonneg_left h1' (sq_nonneg _))
  have hr : (∑ i,∑ l,(fderiv ℝ M w (basisDir l) z i)^2) = ∑ l,‖v l‖^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    exact energy_coord_eq_sq_norm _
  rw [hr]
  calc
    _ ≤ ∑ l, (2*a^2)*(‖c l‖^2+‖j l‖^2) := sum_le_sum (fun l _=>hNormSq l)
    _ = (2*a^2)*((∑ l,‖c l‖^2)+(∑ l,‖j l‖^2)) := by rw [← mul_sum,sum_add_distrib]
    _ ≤ (2*a^2)*(d^2*‖z‖^2+e^2*(b^2*‖z‖^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hD hE') (by positivity)
    _ = _ := by ring

end
end ColdStartV13.GainClockInverseHSCap
