import ColdStartV13.VisitPrecisionGap
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dimension-free Gaussian-noise Bessel estimate

For any square-integrable scalar test of a standard Gaussian, the sum
of squared correlations with the independent coordinates is at most
the second moment. This is the finite Gaussian Bessel component of
Appendix B; the derivative-to-correlation equality is kept explicit.
-/

namespace ColdStartV13.VisitGaussianBessel

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev gamma (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure E := stdGaussian E

private theorem coordinate_L2 (e : E) : MemLp (fun z : E => ⟪e,z⟫) 2 (gamma E) :=
  IsGaussian.memLp_two_id.const_inner e

private theorem coordinate_gram (e f : E) :
    (∫ z, ⟪e,z⟫*⟪f,z⟫ ∂gamma E) = ⟪e,f⟫ := by
  have h := covarianceBilin_apply (μ:=gamma E) IsGaussian.memLp_two_id e f
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply] at h
  simpa only [id_eq,integral_id_stdGaussian,sub_zero] using h.symm

omit [BorelSpace E] in
private theorem toLp_inner {f g : E → ℝ} (hf : MemLp f 2 (gamma E)) (hg : MemLp g 2 (gamma E)) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ z, f z*g z ∂gamma E := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hw
  rw [hz,hw,real_inner_comm,Real.inner_apply,mul_comm]

theorem standard_noise_bessel {ι : Type*} [Fintype ι] (e : ι → E)
    (he : Orthonormal ℝ e) (g : E → ℝ) (hg : MemLp g 2 (gamma E)) :
    (∑ i, (∫ z, ⟪e i,z⟫*g z ∂gamma E)^2) ≤ ∫ z, g z^2 ∂gamma E := by
  classical
  let coord (i : ι) := (coordinate_L2 (e i)).toLp (fun z => ⟪e i,z⟫)
  have hOrth : Orthonormal ℝ coord := by
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    change ⟪(coordinate_L2 (e i)).toLp _,(coordinate_L2 (e j)).toLp _⟫ = _
    rw [toLp_inner,coordinate_gram,he]
  have h := hOrth.sum_inner_products_le (s:=univ) (hg.toLp g)
  rw [← real_inner_self_eq_norm_sq,toLp_inner] at h
  simp only [coord,toLp_inner,Real.norm_eq_abs,sq_abs] at h
  simpa only [pow_two] using h

theorem standard_noise_bessel_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → E)
    (he : Orthonormal ℝ e) (g : κ → E → ℝ) (hg : ∀ j, MemLp (g j) 2 (gamma E)) :
    (∑ j, ∑ i, (∫ z, ⟪e i,z⟫*g j z ∂gamma E)^2) ≤
      ∫ z, ∑ j, (g j z)^2 ∂gamma E := by
  rw [integral_finsetSum _ (fun j _ => (hg j).integrable_sq)]
  exact sum_le_sum (fun j _ => standard_noise_bessel e he (g j) (hg j))

/-- The Bessel consequence of a provided Gaussian integration-by-parts
identity. D is the lower derivative observed in the upper row, and σ
is the independent-noise standard deviation. -/
theorem projected_derivative_square {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → E) (he : Orthonormal ℝ e) (g : κ → E → ℝ)
    (hg : ∀ j, MemLp (g j) 2 (gamma E)) (D : κ → ι → ℝ) (σ : ℝ)
    (hibp : ∀ j i, D j i = σ⁻¹*(∫ z, ⟪e i,z⟫*g j z ∂gamma E)) :
    (∑ j, ∑ i, (D j i)^2) ≤ σ⁻¹^2*∫ z, ∑ j, (g j z)^2 ∂gamma E := by
  simp_rw [hibp,mul_pow,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left (standard_noise_bessel_matrix e he g hg)
  exact sq_nonneg _

theorem shifted_block_projected_derivative_square {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → E) (he : Orthonormal ℝ e) (g : κ → E → ℝ)
    (hg : ∀ j, MemLp (g j) 2 (gamma E)) (D : κ → ι → ℝ) {c p v a : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hp : p ∈ Set.Icc a (a+1)) (hv : v ∈ Set.Icc (a+2) (a+3))
    (hibp : ∀ j i, D j i = (√(1-(VisitPrecisionGap.relativeGain c p v)^2))⁻¹*
      (∫ z, ⟪e i,z⟫*g j z ∂gamma E)) :
    (∑ j, ∑ i, (D j i)^2) ≤ (2*v)^2*∫ z, ∑ j, (g j z)^2 ∂gamma E := by
  have h := projected_derivative_square e he g hg D _ hibp
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun z => sum_nonneg fun j _ => sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity)
    (VisitPrecisionGap.shifted_block_noise_norm hc₀ hc₁ ha hp hv) 2

end
end ColdStartV13.VisitGaussianBessel
