import ColdStartV13.GainClockSecond

/-! Exact derivative of the true inverse-times-center variation matrix.
This makes the remaining tested Hessian hypotheses explicit. -/

namespace ColdStartV13.GainClockInverseVariation

noncomputable section

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 750000 in
theorem variation_derivative_from_left_inverse (J I : W→W→L[ℝ]W)
    (C M : W→X→L[ℝ]W) (w h : W) (z : X)
    (hJ : DifferentiableAt ℝ J w) (hM : DifferentiableAt ℝ M w)
    (hC : DifferentiableAt ℝ C w)
    (hJM : ∀ p, (J p).comp (M p) = -C p)
    (hIJ : (I w).comp (J w) = ContinuousLinearMap.id ℝ W) :
    (fderiv ℝ M w h) z =
      -(I w) (fderiv ℝ C w h z + fderiv ℝ J w h (M w z)) := by
  have hd := hJ.hasFDerivAt.clm_comp hM.hasFDerivAt
  have heq : (fun p => (J p).comp (M p)) = fun p => -C p := funext hJM
  rw [heq] at hd
  have he := congrArg (fun L : W→L[ℝ](X→L[ℝ]W) => L h z) (hd.fderiv.symm.trans
    hC.hasFDerivAt.neg.fderiv)
  have he' : J w (fderiv ℝ M w h z) + (fderiv ℝ J w h) (M w z) =
      -(fderiv ℝ C w h z) := by
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      neg_apply, ContinuousLinearMap.compL_apply] using he
  have hh := congrArg (I w) he'
  simp only [map_add,map_neg] at hh
  have hid' (y : W) : I w (J w y) = y :=
    congrArg (fun l : W→L[ℝ]W => l y) hIJ
  rw [hid'] at hh
  rw [map_add,neg_add]
  exact (eq_sub_of_add_eq hh).trans (by abel)

/-- The spatial inverse appearing in the actual gain field is the
inverse of the same endpoint derivative, by the two chain rules. -/
theorem equiv_fderiv_inverse_pair (A : W≃W) (w : W)
    (hA : DifferentiableAt ℝ (⇑A) w)
    (hI : DifferentiableAt ℝ (⇑A.symm) (A w)) :
    (fderiv ℝ (⇑A.symm) (A w)).comp (fderiv ℝ (⇑A) w) =
        ContinuousLinearMap.id ℝ W ∧
      (fderiv ℝ (⇑A) w).comp (fderiv ℝ (⇑A.symm) (A w)) =
        ContinuousLinearMap.id ℝ W := by
  have h₁ := (hI.hasFDerivAt.comp w hA.hasFDerivAt).fderiv
  have hA' : HasFDerivAt (⇑A) (fderiv ℝ (⇑A) w) (A.symm (A w)) := by
    simpa only [A.symm_apply_apply] using hA.hasFDerivAt
  have h₂ := (hA'.comp (A w) hI.hasFDerivAt).fderiv
  rw [show (⇑A.symm ∘ ⇑A : W→W) = id from funext A.symm_apply_apply,fderiv_id] at h₁
  rw [show (⇑A ∘ ⇑A.symm : W→W) = id from funext A.apply_symm_apply,fderiv_id] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

end
end ColdStartV13.GainClockInverseVariation
