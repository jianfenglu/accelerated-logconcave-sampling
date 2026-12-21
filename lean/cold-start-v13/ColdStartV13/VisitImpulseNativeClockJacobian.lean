import ColdStartV13.VisitImpulseScheduledLagMeas

namespace ColdStartV13.VisitImpulseNativeClockJacobian
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitImpulseCompactLagMeas ColdStartV13.LocalZeroGainBlock
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X

/-- The true scheduled zero-impulse fibre Jacobian has norm at most
two. The position/ancestor centre stays fixed on this fibre. -/
theorem bound (C : Data d) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (t : Icc (0 : ℝ) 1) (x : X) (w : B) :
    ‖fderiv ℝ (fun z : B => phi0 C.frame hr hr₁ t (x,z)) w‖ ≤ (2 : ℝ) := by
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr hr₁ t
  let G : B → B := fun z => correction C.frame hr hr₁ t (x,z)
  have hGL : LipschitzWith k G := by
    simpa [G, Function.comp_def] using
      hLip.comp ((LipschitzWith.const x).prodMk (LipschitzWith.id : LipschitzWith 1 (id : B → B)))
  have hG : Differentiable ℝ G :=
    ((correction_contDiff C.frame hr hr₁ t (fun t ht _ => scheduled_force_two C t ht)
      (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hEq : fderiv ℝ (fun z : B => phi0 C.frame hr hr₁ t (x,z)) w =
      1 - fderiv ℝ G w :=
    ((hasFDerivAt_id w).sub (hG w).hasFDerivAt).fderiv
  rw [hEq]
  have hDG : ‖fderiv ℝ G w‖ ≤ (k : ℝ) := (hG w).hasFDerivAt.le_of_lipschitz hGL
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk.le
  have hI : ‖(1 : B →L[ℝ] B)‖ ≤ 1 := norm_id_le
  exact (norm_sub_le _ _).trans (by linarith only [hDG,hk',hI])

end
end ColdStartV13.VisitImpulseNativeClockJacobian
#print axioms ColdStartV13.VisitImpulseNativeClockJacobian.bound
