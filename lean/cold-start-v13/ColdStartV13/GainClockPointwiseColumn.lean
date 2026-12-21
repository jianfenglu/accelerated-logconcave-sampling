import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Upgrade the weak Gaussian column adjoint identity to pointwise
divergence for continuous genuine fields, with compact test functions. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology ContDiff
namespace ColdStartV13.GainClockPointwiseColumn

noncomputable section
open ColdStartV13.GaussianSobolev
open ColdStartV13.GaussianGibbsIBP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open private potential_contDiff potential_partial partition_integrable coord_memLp
  partial_contDiff partial_compact partial_mul
  from ColdStartV13.GaussianSobolev

private theorem adjoint_pair_compact_test (i : ι) {f g : V ι → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    (∫ z, adjoint i f z*g z ∂gaussian ι) =
      ∫ z, f z*partialD i g z ∂gaussian ι := by
  let W : V ι → ℝ := potential
  let p := gaussian ι
  let u : V ι → ℝ := fun z => f z*g z
  have hu : ContDiff ℝ 1 u := hf.mul hg
  have huc : HasCompactSupport u := hgc.mul_left
  have hW : Differentiable ℝ W := potential_contDiff.differentiable (by norm_num)
  have hiW : MemLp (fun z => fderiv ℝ W z (basisDir i)) 2 p := by
    simpa only [W,potential_partial] using coord_memLp i
  have hUd : Integrable (partialD i u) p :=
    ((partial_contDiff (k := 0) hu i).continuous.integrable_of_hasCompactSupport (partial_compact huc i))
  have hU2 : MemLp u 2 p := hu.continuous.memLp_of_hasCompactSupport huc
  have h := integral_fderiv_eq_integral_score_mul W u (basisDir i) hW
    (hu.differentiable one_ne_zero) partition_integrable hiW hU2 hUd
  change (∫ z, partialD i u z ∂p) = ∫ z, fderiv ℝ W z (basisDir i)*u z ∂p at h
  have hU (z : V ι) : partialD i u z = partialD i f z*g z+f z*partialD i g z :=
    partial_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z) i
  simp_rw [hU,W,potential_partial,u] at h
  have h1 : Integrable (fun z => partialD i f z*g z) p :=
    (((partial_contDiff (k := 0) hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left)
  have h2 : Integrable (fun z => f z*partialD i g z) p :=
    ((hf.continuous.mul (partial_contDiff (k := 0) hg i).continuous).integrable_of_hasCompactSupport
      ((partial_compact hgc i).mul_left))
  have h3 : Integrable (fun z => z i*(f z*g z)) p :=
    (((EuclideanSpace.proj i).continuous.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left)
  rw [integral_add h1 h2] at h
  change (∫ z, adjoint i f z*g z ∂p) = _
  simp_rw [adjoint,sub_mul,mul_assoc]
  rw [integral_sub h3 h1]
  linarith


private theorem divergence_continuous (f : ι→V ι→ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    Continuous (divergence f) :=
  continuous_finsetSum _ (fun i _ => ((EuclideanSpace.proj i).continuous.mul (hf i).continuous).sub
    ((partial_contDiff (k:=0) (hf i) i).continuous))

/-- Equality with the classical divergence is a consequence, not a
regularity or pointwise condition on the manuscript gain fields. -/
theorem column_pointwise_of_weak (f : ι→V ι→ℝ) (S : V ι→ℝ)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hS : Continuous S)
    (hWeak : ∀ ψ : V ι→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ z, ψ z*S z ∂stdGaussian (V ι)) =
        ∫ z, ∑ i, f i z*partialD i ψ z ∂stdGaussian (V ι)) :
    S = divergence f := by
  have hDc := divergence_continuous f hf
  have hAE : S =ᵐ[gaussian ι] divergence f := by
    apply ae_eq_of_integral_contDiff_smul_eq hS.locallyIntegrable hDc.locallyIntegrable
    intro ψ hψ hψs
    have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hW := hWeak ψ hψ' hψs
    rw [← gaussian_eq_stdGaussian] at hW
    have hU (i : ι) : Integrable (fun z => f i z*partialD i ψ z) (gaussian ι) :=
      ((hf i).continuous.mul (partial_contDiff (k:=0) hψ' i).continuous).integrable_of_hasCompactSupport
        ((partial_compact hψs i).mul_left)
    have hA (i : ι) : Integrable (fun z => adjoint i (f i) z*ψ z) (gaussian ι) :=
      ((((EuclideanSpace.proj i).continuous.mul (hf i).continuous).sub
        (partial_contDiff (k:=0) (hf i) i).continuous).mul hψ'.continuous).integrable_of_hasCompactSupport
          hψs.mul_left
    simp only [smul_eq_mul]
    rw [hW,integral_finsetSum univ (fun i _ => hU i)]
    simp_rw [divergence,mul_sum,mul_comm (ψ _)]
    rw [integral_finsetSum univ (fun i _ => hA i)]
    exact sum_congr rfl (fun i _ => (adjoint_pair_compact_test i (hf i) hψ' hψs).symm)
  have hAC : (volume : Measure (V ι)) ≪ gaussian ι :=
    absolutelyContinuous_tilted partition_integrable
  exact Measure.eq_of_ae_eq (hAC.ae_le hAE) hS hDc

end
end ColdStartV13.GainClockPointwiseColumn
