import ColdStartV13.VisitMomentumSemigroup
import ColdStartV13.HeatPosteriorJointMoments
import ColdStartV13.VisitMomentumPair

/-! The actual momentum score Hessian entries are integrable even when
the unsmoothed physical fibre law has no moments. -/
namespace ColdStartV13.VisitMomentumIntegrability

open Real MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumForm
open ColdStartV13.GaussianConvolution ColdStartV13.HeatPosteriorJointMoments ColdStartV13.HeatTail
open private posterior_moments posterior_shift_second posterior_norm_second posterior_inner_second_le from ColdStartV13.HeatTail
open private qEntry_continuous from ColdStartV13.VisitMomentumPair
open scoped RealInnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem smoothed_covariance_pointwise_bound (ν : Measure (V I)) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) (x e g : V I) (he : ‖e‖ = 1) (hg : ‖g‖ = 1) :
    |covarianceBilin (GaussianConvolution.posterior ν √u x) g e| ≤
      ∫ a, ‖a-x‖^2 ∂GaussianConvolution.posterior ν √u x := by
  obtain ⟨hP,hX,_,_⟩ := posterior_moments ν hu x
  have hEq : GaussianConvolution.posterior ν √u x = HeatEquation.posterior ν u x := by
    unfold GaussianConvolution.posterior HeatEquation.posterior
    rw [Real.sq_sqrt hu.le]
  rw [hEq,posterior_norm_second]
  let P := HeatEquation.posterior ν u x
  let J := HeatEquation.secondIntegral ν u x / HeatEquation.normalizer ν u x
  have hJE : covarianceBilin P e e ≤ J := by
    have h := posterior_inner_second_le ν hu x e he
    rw [←posterior_shift_second hX x e] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hJG : covarianceBilin P g g ≤ J := by
    have h := posterior_inner_second_le ν hu x g hg
    rw [←posterior_shift_second hX x g] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hCp := covarianceBilin_self_nonneg (μ:=P) (e+g)
  have hCm := covarianceBilin_self_nonneg (μ:=P) (e-g)
  simp only [map_add,add_apply,covarianceBilin_comm (μ:=P) g e] at hCp
  simp only [map_sub,sub_apply,covarianceBilin_comm (μ:=P) g e] at hCm
  change |covarianceBilin P g e| ≤ J
  rw [covarianceBilin_comm (μ:=P) g e,abs_le]
  exact ⟨by linarith only [hCp,hJE,hJG],by linarith only [hCm,hJE,hJG]⟩

theorem physical_momentum_entry_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (i j : I) :
    Integrable (qEntry (physicalMomentumPotential μ c p) i j) (physicalMomentumLaw μ c p) := by
  let ν := scaledPrior μ c p
  let u := physicalNoiseVariance c p
  let W := physicalMomentumPotential μ c p
  let e := basisDir i
  let g := basisDir j
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : V I => absoluteGain c p • x) μ from by fun_prop)).mpr inferInstance
  have hP : 0 < p := by linarith
  have hU : 0 < u := (by positivity : 0 < 1/(2*p)).trans_le (physical_noise_lower hc₀ hc₁ hp)
  let h := fun x => ∫ a, ‖a-x‖^2 ∂GaussianConvolution.posterior ν √u x
  have hI : Integrable h (physicalMomentumLaw μ c p) :=
    gaussian_posterior_displacement_integrable ν hU
  let : IsProbabilityMeasure (physicalMomentumLaw μ c p) := HeatEndpoint.isProbabilityMeasure_heatLaw ν u
  have hW := physical_momentum_contDiff μ hc₀ hc₁ hp
  have hIS := (integrable_const (μ:=physicalMomentumLaw μ c p) (1+u⁻¹)).add (hI.const_mul (u^2)⁻¹)
  refine hIS.mono' (qEntry_continuous W hW i j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have he : ‖e‖ = 1 := by simp [e,basisDir]
  have hg : ‖g‖ = 1 := by simp [g,basisDir]
  have hE := (abs_real_inner_le_norm e g).trans_eq (by rw [he,hg,one_mul])
  have hD : |if i=j then (1:ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  rw [Real.norm_eq_abs,qEntry_hessian_coords W hW i j]
  change |(if i=j then 1 else 0) - fderiv ℝ (fderiv ℝ (smoothedPotential ν √u)) x e g| ≤
    (1+u⁻¹)+(u^2)⁻¹*h x
  rw [posterior_hessian_eq ν (sqrt_pos.mpr hU)]
  have hS : (√u)^4 = u^2 := by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sq_sqrt hU.le]
  rw [Real.sq_sqrt hU.le,hS]
  calc
    _ ≤ |if i=j then (1:ℝ) else 0| +
      (|u⁻¹ * ⟪e,g⟫|+|(u^2)⁻¹ * covarianceBilin (GaussianConvolution.posterior ν √u x) e g|) :=
      (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ _ := by
      rw [abs_mul (u⁻¹) _,abs_mul ((u^2)⁻¹) _,abs_of_nonneg (show 0 ≤ u⁻¹ from inv_nonneg.mpr hU.le),
        abs_of_nonneg (show 0 ≤ (u^2)⁻¹ from inv_nonneg.mpr (sq_nonneg _)),←add_assoc]
      refine add_le_add (add_le_add hD ?_) ?_
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hU.le)
      · exact mul_le_mul_of_nonneg_left (smoothed_covariance_pointwise_bound ν hU x g e hg he)
          (inv_nonneg.mpr (sq_nonneg _))

end
end ColdStartV13.VisitMomentumIntegrability
