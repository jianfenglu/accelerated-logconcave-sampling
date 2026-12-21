import ColdStartV13.GainAngularL2
import ColdStartV13.ForceTestedFrechet

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GainAngularL2 (stdGaussian_inner_square)

namespace ColdStartV13.GainBilinearGaussian

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : NormedAddCommGroup (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

omit [DecidableEq ι] in
private theorem linear_gaussian_integrable_sq (L : V ι→L[ℝ]ℝ) :
    Integrable (fun z => (L z)^2) (stdGaussian (V ι)) := by
  let ν := stdGaussian (V ι)
  have hSq : Integrable (fun z : V ι => ‖z‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      (IsGaussian.memLp_two_id : MemLp (id : V ι→V ι) 2 ν)
  refine (hSq.const_mul (‖L‖^2)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((L.continuous.pow 2).aestronglyMeasurable)
  · rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    have h := L.le_opNorm z
    simpa only [Real.norm_eq_abs,sq_abs] using
      (pow_le_pow_left₀ (norm_nonneg _) h 2)

omit [DecidableEq ι] in
private theorem linear_gaussian_square (L : V ι→L[ℝ]ℝ) :
    (∫ z, (L z)^2 ∂stdGaussian (V ι)) = ‖(toDual ℝ (V ι)).symm L‖^2 := by
  have h := stdGaussian_inner_square ((toDual ℝ (V ι)).symm L)
  simpa only [toDual_symm_apply] using h

private theorem linear_dual_parseval (L : V ι→L[ℝ]ℝ) :
    ‖(toDual ℝ (V ι)).symm L‖^2 = ∑ i : ι, (L (basisDir i))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl (fun i _ => ?_)
  have hcoord : inner ℝ ((toDual ℝ (V ι)).symm L) (basisDir i) =
      ((toDual ℝ (V ι)).symm L).ofLp i := by
    unfold basisDir
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← hcoord,toDual_symm_apply]

set_option maxHeartbeats 500000 in
/-- Isometry for a mixed first chaos in two independent standard Gaussian
rows. The bound has the squared Hilbert-Schmidt coefficient, not a bound on
the product of squared Gaussian lengths. -/
theorem independent_bilinear_gaussian_square (T : V ι→L[ℝ]V ι→L[ℝ]ℝ) :
    (∫ p, (T p.1 p.2)^2 ∂((stdGaussian (V ι)).prod (stdGaussian (V ι)))) =
      ∑ i : ι, ∑ j : ι, (T (basisDir i) (basisDir j))^2 := by
  let ν := stdGaussian (V ι)
  let f := fun (p : V ι×V ι) => (T p.1 p.2)^2
  have hf : Continuous f := ((T.continuous.comp continuous_fst).clm_apply continuous_snd).pow _
  have hs : Integrable (fun z : V ι => ‖z‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      (IsGaussian.memLp_two_id : MemLp (id : V ι→V ι) 2 ν)
  have hDom : Integrable (fun p : V ι×V ι => ‖T‖^2 * (‖p.1‖^2 * ‖p.2‖^2)) (ν.prod ν) :=
    (hs.mul_prod hs).const_mul _
  have hI : Integrable f (ν.prod ν) := hDom.mono' hf.aestronglyMeasurable (ae_of_all _ fun p => by
    have hn := (T p.1).le_opNorm p.2
    have hk := hn.trans (mul_le_mul_of_nonneg_right (T.le_opNorm p.1) (norm_nonneg p.2))
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hk 2
    simpa only [f,Real.norm_eq_abs,sq_abs,Real.norm_of_nonneg (sq_nonneg _),mul_pow,mul_assoc] using hpow)
  change (∫ p, f p ∂(ν.prod ν)) = _
  rw [integral_prod _ hI]
  have hpre : (fun w : V ι => ∫ g, f (w,g) ∂ν) =
      (fun w => ∑ j : ι, (T w (basisDir j))^2) := by
    funext w
    exact (linear_gaussian_square (T w)).trans (linear_dual_parseval (T w))
  rw [hpre]
  have hL (j : ι) : Integrable (fun w => (T w (basisDir j))^2) ν :=
    linear_gaussian_integrable_sq (T.flip (basisDir j))
  rw [integral_finsetSum _ (fun j _ => hL j),sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  exact (linear_gaussian_square (T.flip (basisDir j))).trans
    (linear_dual_parseval (T.flip (basisDir j)))

end
end ColdStartV13.GainBilinearGaussian
