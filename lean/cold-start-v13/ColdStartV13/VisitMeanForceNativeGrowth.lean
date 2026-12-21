import ColdStartV13.VisitCoefficientArrayCurvature

/-! The true finite-p regression mark has linear growth already by
the checked Gaussian-convolution log-derivative bound.  This does
not require integrable moments, convexity or a Gaussian upper tail
of the conditional input probability law. -/
namespace ColdStartV13.VisitMeanForceNativeGrowth
open Set Finset Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.HeatEquation ColdStartV13.HeatTail
open private quad_hd from ColdStartV13.VisitCoefficientArrayCurvature
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d

theorem blockNorm (e:Fin m→ℝ) (z:X):
    ‖lift e z‖=√(∑ j,e j^2)*‖z‖:=by
  have hMass:0≤∑ j,e j^2:=sum_nonneg fun _ _=>sq_nonneg _
  have hL:0≤‖lift e z‖:=norm_nonneg _
  have hR:0≤√(∑j,e j^2)*‖z‖:=by positivity
  have hpow:‖lift e z‖^2=(√(∑j,e j^2)*‖z‖)^2:=by
    rw [mul_pow,Real.sq_sqrt hMass,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type]
    simp only [lift_apply,mul_pow,← mul_sum,sum_mul]
  exact le_antisymm ((sq_le_sq₀ hL hR).mp hpow.le) ((sq_le_sq₀ hR hL).mp hpow.ge)

theorem original_z (μ:Measure X) [IsProbabilityMeasure μ] {β:ℝ}
    (hb:0<β) (hβ:β^2<1):
    ∃ C:ℝ,0≤C ∧ ∀x, ‖z μ β x‖≤C*(1+‖x‖):=by
  let ν:=scaledPrior μ β
  let τ:=1-β^2
  have hτ:0<τ:=sub_pos.mpr hβ
  let : IsProbabilityMeasure ν:=
    (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (fun x:X=>β • x) μ by fun_prop)).2 inferInstance
  let F:=potential ν τ
  obtain ⟨C,hC,hA⟩:=spatial_window_bounds ν hτ (le_refl τ)
  have hOp (x:X):‖fderiv ℝ F x‖≤C*(1+‖x‖):=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    by_cases hu:u=0
    · simp [hu]
    · let w:=‖u‖⁻¹ • u
      have hup:0<‖u‖:=norm_pos_iff.mpr hu
      have hw:‖w‖=1:=by
        rw [show w=‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hup.le)]
        exact inv_mul_cancel₀ hup.ne'
      have hU: u=‖u‖ • w:=by
        rw [show w=‖u‖⁻¹ • u from rfl,smul_smul,mul_inv_cancel₀ hup.ne',one_smul]
      have hW : ‖fderiv ℝ F x w‖≤C*(1+‖x‖):=
        (hA τ (mem_Icc.mpr ⟨le_rfl,le_rfl⟩) x w hw).1
      conv_lhs => rw [hU]
      rw [map_smul,norm_smul,Real.norm_of_nonneg hup.le]
      exact (mul_le_mul_of_nonneg_left hW hup.le).trans_eq (mul_comm _ _)
  have hF:ContDiff ℝ 2 F:=by
    obtain ⟨hc,hp⟩:=gaussian_density_contDiff_pos ν hτ
    exact (hc.log (fun x=>(hp x).ne')).neg
  have hEll:ell μ β=(fun x:X=> -(F x)-Real.log (prefactor X 1)+quad x):=by
    funext x
    simp only [ell,F,potential,ν,τ,neg_neg,quad]
  refine ⟨(C+1)/β,div_nonneg (by positivity) hb.le,fun x=>?_⟩
  have hFD : fderiv ℝ (ell μ β) x= -(fderiv ℝ F x)+innerSL ℝ x:=by
    rw [hEll]
    exact ((((hF.differentiable (by norm_num) x).hasFDerivAt.neg).sub_const _).add (quad_hd x)).fderiv
  have hQ:‖innerSL ℝ x‖=‖x‖:=(toDual ℝ X).norm_map x
  rw [z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),LinearIsometryEquiv.norm_map,hFD]
  calc
    _ ≤ β⁻¹*(‖fderiv ℝ F x‖+‖x‖):=mul_le_mul_of_nonneg_left
      (by simpa only [norm_neg,hQ] using norm_add_le (-(fderiv ℝ F x)) (innerSL ℝ x))
      (inv_nonneg.mpr hb.le)
    _ ≤ β⁻¹*((C+1)*(1+‖x‖)):=mul_le_mul_of_nonneg_left (by linarith [hOp x])
      (inv_nonneg.mpr hb.le)
    _ = _:=by rw [div_eq_mul_inv];ring

end
end ColdStartV13.VisitMeanForceNativeGrowth
#print axioms ColdStartV13.VisitMeanForceNativeGrowth.blockNorm
#print axioms ColdStartV13.VisitMeanForceNativeGrowth.original_z
