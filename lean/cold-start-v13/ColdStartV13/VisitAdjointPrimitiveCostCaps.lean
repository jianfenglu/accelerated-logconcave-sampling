import ColdStartV13.VisitMatrixPositionCutoff

namespace ColdStartV13.VisitAdjointPrimitiveCostCaps
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped RealInnerProductSpace
noncomputable section

variable {I E K : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

omit [FiniteDimensional ℝ E] in
theorem hsSq_le_op (e : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) {b : ℝ}
    (hA : ‖A‖ ≤ b) : hsSq e A ≤ (Fintype.card I:ℝ)*b^2 := by
  unfold hsSq
  have h (i : I) : ‖A (e i)‖ ≤ b := by
    have hp := A.le_opNorm (e i)
    rw [e.orthonormal.norm_eq_one i,mul_one] at hp
    exact hp.trans hA
  calc
    _ ≤ ∑ _ : I, b^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

omit [FiniteDimensional ℝ E] in
theorem hsSq_comp_le (e : OrthonormalBasis I ℝ E) (A B : E →L[ℝ] E) {b : ℝ}
    (hb : 0 ≤ b) (hA : ‖A‖ ≤ b) (hB : ‖B‖ ≤ b) :
    hsSq e (A.comp B) ≤ (Fintype.card I:ℝ)*b^4 := by
  have h := hsSq_le_op e (A.comp B)
    ((opNorm_comp_le A B).trans (mul_le_mul hA hB (norm_nonneg _) hb))
  exact h.trans_eq (by ring)

private theorem pow_two_le_four {b : ℝ} (hb : 1 ≤ b) : b^2 ≤ b^4 := by
  have h1 : 1 ≤ b^2 := one_le_pow₀ hb
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg b)]

theorem raw_source_cost_caps (e : OrthonormalBasis I ℝ E)
    (T H M : E →L[ℝ] E) (J : E →L[ℝ] (E →L[ℝ] E))
    (N : E →L[ℝ] (K →L[ℝ] E)) (u : E) {b : ℝ}
    (hb : 1 ≤ b) (hT : ‖T‖ ≤ b) (hH : ‖H‖ ≤ b) (hM : ‖M‖ ≤ b)
    (hJ : ‖J‖ ≤ b) (hN : ‖N‖ ≤ b) (hu : ‖u‖ ≤ b) :
    let d := (Fintype.card I : ℝ)
    hsSq e T ≤ d*b^4 ∧ hsSq e (H.comp T) ≤ d*b^4 ∧ hsSq e (M.comp T) ≤ d*b^4 ∧
    (∑ i, hsSq e (J (e i))) ≤ d^2*b^4 ∧
    (∑ i, hsSq e ((N (e i)).adjoint.comp T)) ≤ d^2*b^4 ∧ ‖T‖^2*‖u‖^2 ≤ b^4 := by
  intro d
  have hb₀ : 0 ≤ b := by linarith
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨(hsSq_le_op e T hT).trans (mul_le_mul_of_nonneg_left (pow_two_le_four hb) hd),
    hsSq_comp_le e H T hb₀ hH hT,hsSq_comp_le e M T hb₀ hM hT,?_,?_,?_⟩
  · have hJ' (i : I) : ‖J (e i)‖ ≤ b := by
      have h := J.le_opNorm (e i)
      rw [e.orthonormal.norm_eq_one i,mul_one] at h
      exact h.trans hJ
    calc
      _ ≤ ∑ i : I, d*b^4 := sum_le_sum fun i _ =>
        (hsSq_le_op e _ (hJ' i)).trans (mul_le_mul_of_nonneg_left (pow_two_le_four hb) hd)
      _ = _ := by simp [d]; ring
  · have hN' (i : I) : ‖(N (e i)).adjoint‖ ≤ b := by
      have he := (adjoint : (K →L[ℝ] E) ≃ₗᵢ[ℝ] E →L[ℝ] K).norm_map (N (e i))
      rw [show ‖(N (e i)).adjoint‖ = ‖N (e i)‖ from he]
      have h := N.le_opNorm (e i)
      rw [e.orthonormal.norm_eq_one i,mul_one] at h
      exact h.trans hN
    have comp_bound (i : I) : hsSq e ((N (e i)).adjoint.comp T) ≤ d*b^4 := by
      have hA := ((N (e i)).adjoint.opNorm_comp_le T).trans
        (mul_le_mul (hN' i) hT (norm_nonneg _) hb₀)
      unfold hsSq
      calc
        _ ≤ ∑ _ : I, (b*b)^2 := sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (by
          have h := (((N (e i)).adjoint).comp T).le_opNorm (e j)
          rw [e.orthonormal.norm_eq_one j,mul_one] at h
          exact h.trans hA) _
        _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          dsimp [d]
          ring
    calc
      _ ≤ ∑ _ : I, d*b^4 := sum_le_sum fun i _ => comp_bound i
      _ = _ := by simp [d]; ring
  · calc
      _ ≤ b^2*b^2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hT 2)
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring

end
end ColdStartV13.VisitAdjointPrimitiveCostCaps

