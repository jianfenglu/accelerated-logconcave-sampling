import ColdStartV13.ApproxLMCTransfer
import Mathlib.Analysis.InnerProductSpace.Dual
/-! Exact Gaussian-direction representation of Hilbert–Schmidt squared. -/
namespace ColdStartV13.GaussianHilbertSchmidt
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The squared Hilbert–Schmidt norm, as the sum over a fixed orthonormal basis. -/
def hsSq (L : E →L[ℝ] F) : ℝ :=
  ∑ i, ‖L (stdOrthonormalBasis ℝ E i)‖^2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
theorem hsSq_nonneg (L : E →L[ℝ] F) : 0 ≤ hsSq L :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem gaussian_inner_sq (u : E) :
    ∫ x : E, (inner ℝ u x)^2 ∂stdGaussian E = ‖u‖^2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hh := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id u u
  rw [covarianceBilin_stdGaussian] at hh
  change inner ℝ u u = _ at hh
  simpa [integral_id_stdGaussian, real_inner_self_eq_norm_sq, pow_two] using hh.symm

/-- Gaussian-direction expectation equals the squared Hilbert–Schmidt norm. -/
theorem gaussian_hsSq (L : E →L[ℝ] F) :
    ∫ x : E, ‖L x‖^2 ∂stdGaussian E = hsSq L := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let a := stdOrthonormalBasis ℝ E
  let b := stdOrthonormalBasis ℝ F
  let u := fun j => (toDual ℝ E).symm ((innerSL ℝ (b j)).comp L)
  have hU (j) (x : E) : inner ℝ (u j) x = inner ℝ (b j) (L x) :=
    toDual_symm_apply
  have hΓ := (ColdStartV13.ApproxLMCTransfer.stdGaussian_squared_norm (E:=E)).1
  have hI (j) : Integrable (fun x : E => (inner ℝ (b j) (L x))^2) (stdGaussian E) := by
    apply (hΓ.const_mul (‖u j‖^2)).mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro x
    rw [← hU,Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    rw [← sq_abs (inner ℝ (u j) x)]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (u j) x)
  calc
    (∫ x : E, ‖L x‖^2 ∂stdGaussian E) =
        ∫ x : E, ∑ j, (inner ℝ (b j) (L x))^2 ∂stdGaussian E := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs,sq_abs] using (b.sum_sq_norm_inner_right (L x)).symm)
    _ = ∑ j, ‖u j‖^2 := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        simp_rw [← hU,gaussian_inner_sq]
      · exact fun j _ => hI j
    _ = ∑ j, ∑ i, (inner ℝ (u j) (a i))^2 := by
      apply Finset.sum_congr rfl
      intro j _
      simpa [Real.norm_eq_abs,sq_abs,real_inner_comm (u j)] using (a.sum_sq_norm_inner_right (u j)).symm
    _ = hsSq L := by
      rw [Finset.sum_comm,hsSq]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [hU]
      simpa [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (L (a i))

theorem gaussian_lintegral_hsSq (L : E →L[ℝ] F) :
    ∫⁻ x : E, ENNReal.ofReal (2*‖L x‖^2) ∂stdGaussian E = ENNReal.ofReal (2*hsSq L) := by
  have hΓ := (ColdStartV13.ApproxLMCTransfer.stdGaussian_squared_norm (E:=E)).1
  have hI : Integrable (fun x : E => ‖L x‖^2) (stdGaussian E) := by
    apply (hΓ.const_mul (‖L‖^2)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (L.le_opNorm x))
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul 2)
    (Filter.Eventually.of_forall fun _ => by positivity),integral_const_mul,gaussian_hsSq]

end
end ColdStartV13.GaussianHilbertSchmidt
