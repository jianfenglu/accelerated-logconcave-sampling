import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The RMS material derivative in §6.2 is a Hilbert norm derivative
after pulling back to the fixed law. Regularization by a positive
offset also handles vanishing RMS without assuming differentiability
of the unregularized norm at zero. -/
namespace ColdStartV13.VisitMaterialRMS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem regularized_rms_material_speed {f : ℝ → E} {D : E} {t ε : ℝ}
    (hf : HasDerivAt f D t) (hε : 0 < ε) :
    let R := fun s => Real.sqrt (‖f s‖^2 + ε)
    let R' := inner ℝ (f t) D / R t
    HasDerivAt R R' t ∧ |R'|^2 ≤ ‖D‖^2 := by
  dsimp
  have hpos : 0 < ‖f t‖^2 + ε := by positivity
  have hroot : 0 < Real.sqrt (‖f t‖^2 + ε) := Real.sqrt_pos.2 hpos
  have hnorm : ‖f t‖ ≤ Real.sqrt (‖f t‖^2 + ε) := by
    exact (Real.le_sqrt (norm_nonneg _) hpos.le).2 (by linarith)
  constructor
  · apply (HasDerivAt.sqrt (show HasDerivAt (fun s => ‖f s‖^2 + ε) _ t from hf.norm_sq.add_const ε) hpos.ne').congr_deriv
    field_simp
  · refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 ?_
    rw [abs_div, abs_of_pos hroot]
    apply (div_le_iff₀ hroot).2
    calc
      |inner ℝ (f t) D| ≤ ‖f t‖ * ‖D‖ := by simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (f t) D)
      _ ≤ ‖D‖ * Real.sqrt (‖f t‖^2 + ε) := by
        rw [mul_comm ‖D‖]
        exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

end ColdStartV13.VisitMaterialRMS
