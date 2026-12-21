import ColdStartV13.VisitMatrixKlein

/-! Matrix-functional calculus comparisons at a positive spectral gap.

Quantitative continuity uses actual two-eigenbasis Hilbert–Schmidt
expansions; eigenvectors are not selected measurably and need not move
continuously. This controls the spectral root and the Klein tangent log.
-/

namespace ColdStartV13.VisitSpectralContinuity

open Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitMatrixKlein
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I]

def spectralMap (φ : ℝ → ℝ) (A : E →L[ℝ] E) (hA : A.IsSymmetric) : E →L[ℝ] E :=
  spectralDiagonal (hA.eigenvectorBasis rfl) (fun i => φ (hA.eigenvalues rfl i))

theorem scalar_log_gap {a b η : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    |log a-log b| ≤ η⁻¹*|a-b| := by
  have hpA := hη.trans_le ha
  have hpB := hη.trans_le hb
  have hp (x y : ℝ) (hx : η ≤ x) (hy : η ≤ y) (hyx : y ≤ x) :
      log x-log y ≤ η⁻¹*(x-y) := by
    have hy' := hη.trans_le hy
    rw [← log_div (hη.trans_le hx).ne' hy'.ne']
    refine (log_le_sub_one_of_pos (div_pos (hη.trans_le hx) hy')).trans ?_
    rw [show x/y-1 = (x-y)/y by field_simp, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hη hy
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hpB h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hp a b ha hb h
  · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log hpA h)),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,neg_sub]
    exact hp b a hb ha h

theorem scalar_sqrt_one_gap {a b η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (hb : η ≤ b) :
    |√a-√b| ≤ (√η)⁻¹*|a-b| := by
  have hB := hη.le.trans hb
  have hE : a-b = (√a-√b)*(√a+√b) := by nlinarith [sq_sqrt ha,sq_sqrt hB]
  have hPos : 0 < √η := sqrt_pos.2 hη
  rw [hE,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),inv_mul_eq_div]
  apply (le_div_iff₀ hPos).2
  have hSum : √η ≤ √a+√b := (sqrt_le_sqrt hb).trans (le_add_of_nonneg_left (sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left hSum (abs_nonneg _)

theorem spectral_map_hs_bound (A B : E →L[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (φ : ℝ → ℝ) {k : ℝ}
    (hLip : ∀ (i j : Fin (Module.finrank ℝ E)), 
      |φ (hA.eigenvalues rfl i)-φ (hB.eigenvalues rfl j)| ≤ k*|hA.eigenvalues rfl i-hB.eigenvalues rfl j|) :
    hsSq (hB.eigenvectorBasis rfl) (spectralMap φ A hA-spectralMap φ B hB) ≤
      k^2*hsSq (hB.eigenvectorBasis rfl) (A-B) := by
  let u := hA.eigenvectorBasis rfl
  let v := hB.eigenvectorBasis rfl
  have hS := hs_two_spectra u v (spectralMap φ A hA) (spectralMap φ B hB)
     (diagonal_adjoint _ _) _ _ (diagonal_eigen _ _) (diagonal_eigen _ _)
  have hA' := hs_two_spectra u v A B hA.clm_adjoint_eq _ _
    (hA.apply_eigenvectorBasis rfl) (hB.apply_eigenvectorBasis rfl)
  rw [hS,hA',mul_sum]
  apply sum_le_sum fun i _ => ?_
  rw [mul_sum]
  apply sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [mul_pow,sq_abs,RCLike.ofReal_real_eq_id,id_eq] using (pow_le_pow_left₀ (abs_nonneg _) (hLip i j) 2)

theorem eigen_lower_of_form (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (η : ℝ) (h : ∀ x, η*‖x‖^2 ≤ ⟪x,A x⟫) :
    ∀ i : Fin (Module.finrank ℝ E), η ≤ hA.eigenvalues rfl i := by
  intro i
  have he := h (hA.eigenvectorBasis rfl i)
  have heig : A (hA.eigenvectorBasis rfl i) = hA.eigenvalues rfl i • hA.eigenvectorBasis rfl i :=
    hA.apply_eigenvectorBasis rfl i
  simp only [heig,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (hA.eigenvectorBasis rfl).orthonormal.norm_eq_one,one_pow,mul_one] at he
  exact he

theorem canonical_root_gap (A B : E →L[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {η : ℝ} (hη : 0 < η) (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    hsSq (hB.eigenvectorBasis rfl) (spectralRoot A hA-spectralRoot B hB) ≤
      (√η)⁻¹^2*hsSq (hB.eigenvectorBasis rfl) (A-B) := by
  have hA₀ : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ hA.eigenvalues rfl i :=
    eigen_lower_of_form A hA 0 (by simpa using hAn)
  exact spectral_map_hs_bound A B hA hB sqrt (k := (√η)⁻¹)
    (fun i j => scalar_sqrt_one_gap (hA₀ i) hη (eigen_lower_of_form B hB η hBg j))

theorem canonical_log_gap (A B : E →L[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {η : ℝ} (hη : 0 < η) (hAg : ∀ x, η*‖x‖^2 ≤ ⟪x,A x⟫)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    hsSq (hB.eigenvectorBasis rfl) (spectralMap log A hA-spectralMap log B hB) ≤
      η⁻¹^2*hsSq (hB.eigenvectorBasis rfl) (A-B) :=
  spectral_map_hs_bound A B hA hB log (k := η⁻¹) <|
    fun i j => scalar_log_gap hη (eigen_lower_of_form A hA η hAg i) (eigen_lower_of_form B hB η hBg j)

omit [FiniteDimensional ℝ E] in
theorem op_le_hs (u : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    ‖A‖ ≤ √(hsSq u A) := by
  refine A.opNorm_le_bound (sqrt_nonneg _) (fun x => ?_)
  calc
    ‖A x‖ = ‖∑ i, ⟪u i,x⟫ • A (u i)‖ := by
      conv_lhs => rw [←u.sum_repr x]
      simp only [map_sum,map_smul,u.repr_apply_apply]
    _ ≤ ∑ i, |⟪u i,x⟫| *‖A (u i)‖ := by
      simpa only [norm_smul,Real.norm_eq_abs] using
        (norm_sum_le univ (fun i => ⟪u i,x⟫ • A (u i)))
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |⟪u i,x⟫|) (fun i => ‖A (u i)‖)
      simpa only [sq_abs,u.sum_sq_inner_right,sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg x),
        hsSq,mul_comm] using h

omit [FiniteDimensional ℝ E] in
theorem hs_le_dim_op (u : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    hsSq u A ≤ (Fintype.card I:ℝ)*‖A‖^2 := by
  unfold hsSq
  calc
    _ ≤ ∑ _ : I, ‖A‖^2 := sum_le_sum (fun i _ => ?_)
    _ = _ := by simp
  · simpa only [u.orthonormal.norm_eq_one,mul_one] using
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (u i)) 2

theorem op_spectral_log_gap (A B : E →L[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {η : ℝ} (hη : 0 < η) (hAg : ∀ x, η*‖x‖^2 ≤ ⟪x,A x⟫)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    ‖spectralMap log A hA-spectralMap log B hB‖ ≤
      η⁻¹*√(Module.finrank ℝ E:ℝ)*‖A-B‖ := by
  let u := hB.eigenvectorBasis rfl
  have h :=
    (canonical_log_gap A B hA hB hη hAg hBg).trans
      (mul_le_mul_of_nonneg_left (hs_le_dim_op u (A-B)) (sq_nonneg _))
  refine (op_le_hs u _).trans ((sqrt_le_sqrt h).trans_eq ?_)
  rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg (inv_nonneg.mpr hη.le),
      Fintype.card_fin,sqrt_mul (Nat.cast_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  ring

theorem op_spectral_root_gap (A B : E →L[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {η : ℝ} (hη : 0 < η) (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    ‖spectralRoot A hA-spectralRoot B hB‖ ≤
      (√η)⁻¹*√(Module.finrank ℝ E:ℝ)*‖A-B‖ := by
  let u := hB.eigenvectorBasis rfl
  have h :=
    (canonical_root_gap A B hA hB hη hAn hBg).trans
      (mul_le_mul_of_nonneg_left (hs_le_dim_op u (A-B)) (sq_nonneg _))
  refine (op_le_hs u _).trans ((sqrt_le_sqrt h).trans_eq ?_)
  rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),
      Fintype.card_fin,sqrt_mul (Nat.cast_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  ring

end
end ColdStartV13.VisitSpectralContinuity
