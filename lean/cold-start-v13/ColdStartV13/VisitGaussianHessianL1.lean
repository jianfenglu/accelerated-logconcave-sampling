import ColdStartV13.HeatPosteriorJointMoments
import ColdStartV13.ApproxLMCTransfer

/-! Uniform L¹ curvature pricing for each actual Gaussian observation,
requiring no prior moment or compactness. -/
namespace ColdStartV13.VisitGaussianHessianL1

open Real MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.GaussianConvolution ColdStartV13.HeatPosteriorJointMoments
open ColdStartV13.HeatTail
open private posterior_moments posterior_shift_second posterior_norm_second posterior_inner_second_le from ColdStartV13.HeatTail
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem cov_dom (ν : Measure E) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) (x e g : E) (he : ‖e‖ = 1) (hg : ‖g‖ = 1) :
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

theorem gaussian_relative_hessian_L1 (ν : Measure E) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) (e g : E) (he : ‖e‖=1) (hg : ‖g‖=1) :
    let W := smoothedPotential ν √u
    let Q := fun x => ⟪e,g⟫- fderiv ℝ (fderiv ℝ W) x e g
    Integrable Q (heatLaw ν u) ∧
      (∫ x, |Q x| ∂heatLaw ν u) ≤ 1+(1+(Module.finrank ℝ E:ℝ))/u := by
  dsimp only
  let W := smoothedPotential ν √u
  let Q := fun x => ⟪e,g⟫- fderiv ℝ (fderiv ℝ W) x e g
  let J := fun x => ∫ a, ‖a-x‖^2 ∂GaussianConvolution.posterior ν √u x
  let νo := heatLaw ν u
  have : IsProbabilityMeasure νo := HeatEndpoint.isProbabilityMeasure_heatLaw ν u
  have hI : Integrable J νo := gaussian_posterior_displacement_integrable ν hu
  have hW := smoothedPotential_contDiff ν (sqrt_pos.mpr hu)
  have hC : Continuous Q := by
    have hh := ((hW.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
    exact continuous_const.sub ((hh.clm_apply continuous_const).clm_apply continuous_const)
  have hE := (abs_real_inner_le_norm e g).trans_eq (by rw [he,hg,one_mul])
  have hS : (√u)^4 = u^2 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt hu.le]
  let B := fun x => 1+u⁻¹+(u^2)⁻¹*J x
  have hBI : Integrable B νo := (integrable_const _).add (hI.const_mul _)
  have hQ (x : E) : |Q x| ≤ B x := by
    unfold Q W
    rw [posterior_hessian_eq _ (sqrt_pos.mpr hu),Real.sq_sqrt hu.le,hS]
    calc
      _ ≤ |⟪e,g⟫|+(|u⁻¹*⟪e,g⟫|+|(u^2)⁻¹*covarianceBilin (GaussianConvolution.posterior ν √u x) e g|) :=
        (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ _ := by
        rw [abs_mul (u⁻¹) _,abs_mul ((u^2)⁻¹) _,abs_of_nonneg (show 0 ≤ u⁻¹ from inv_nonneg.mpr hu.le),
          abs_of_nonneg (show 0 ≤ (u^2)⁻¹ from inv_nonneg.mpr (sq_nonneg _)),←add_assoc]
        refine add_le_add (add_le_add hE ?_) ?_
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hu.le)
        · exact mul_le_mul_of_nonneg_left (cov_dom ν hu x g e hg he) (inv_nonneg.mpr (sq_nonneg _))
  have hQI : Integrable Q νo := hBI.mono' hC.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hQ x)
  refine ⟨hQI,?_⟩
  change (∫ x, |Q x| ∂νo) ≤ _
  have hB := integral_mono (hQI.abs) hBI hQ
  calc
    _ ≤ ∫ x, B x ∂νo := hB
    _ = _ := by
      unfold B
      rw [integral_add (integrable_const _) (hI.const_mul _),
        integral_const,probReal_univ,one_smul,integral_const_mul]
      change 1+u⁻¹+(u^2)⁻¹*(∫ x, J x ∂(heatLaw ν u)) = _
      rw [gaussian_posterior_displacement_integral ν hu,
        (ColdStartV13.ApproxLMCTransfer.stdGaussian_squared_norm (E:=E)).2]
      field_simp
      ring

end
end ColdStartV13.VisitGaussianHessianL1
