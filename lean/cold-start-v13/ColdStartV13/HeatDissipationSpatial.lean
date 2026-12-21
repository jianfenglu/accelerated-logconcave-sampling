import ColdStartV13.StandardAxiomAudit
import ColdStartV13.WeightedHeatSpatialIBP
import ColdStartV13.BoundedHeatBounds

/-! The exact spatial cancellation in v13 reverse heat: the flux term
cancels the derivative of the moving reference density. It applies to
arbitrary bounded Lipschitz tests against a genuine bounded backward
heat solution. -/
namespace ColdStartV13.HeatDissipationSpatial
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.BoundedBackwardHeat ColdStartV13.BoundedHeatPDE ColdStartV13.BoundedHeatBounds
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatReferenceContinuity ColdStartV13.RelativeDeBruijn
open ColdStartV13.WeightedHeatSpatialIBP
open scoped Laplacian NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem heat_density_directional_integrable (p : Measure E) [IsProbabilityMeasure p]
    {s : ℝ} (hs : 0 < s) (v : E) : Integrable (directional (density p s) v) volume := by
  obtain ⟨A,hA,hBd⟩ := spatial_window_bounds p hs le_rfl
  have hρ := (gaussian_density_contDiff_pos p hs).1
  have hm : Continuous (directional (density p s) v) :=
    (hρ.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const
  refine ((density_integrable_volume p (show 0 < 2*s by positivity)).const_mul (‖v‖*A)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases hv : v = 0
  · simp only [hv,directional,map_zero,norm_zero,zero_mul,le_refl]
  have hn := norm_pos_iff.mpr hv
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by dsimp [e]; rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hv' : v = ‖v‖ • e := by dsimp [e]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hh := (hBd s ⟨le_rfl,le_rfl⟩ x e he).2.1
  change ‖fderiv ℝ (density p s) x v‖ ≤ (‖v‖*A)*density p (2*s) x
  nth_rw 1 [hv']
  rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

/-- Weighted spatial cancellation under the actual smoothed Gibbs
reference. Both displayed spatial flux summands are genuine integrable
terms, and the remaining derivative of the test is the a.e. derivative
of a Lipschitz function. -/
theorem heat_velocity_laplacian_cancel {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (f h : E →ᵇ ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    let ρ := density (gibbs U) s
    let g := applyHeat h r
    (∫ x, f x*(ρ x*(-(Δ g) x))) +
      (∫ x, 2*f x*ρ x*fderiv ℝ g x (heatVelocity U s x)) =
    ∫ x, ρ x*fderiv ℝ f x (gradient g x) := by
  intro ρ g
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  have hρ := (gaussian_density_contDiff_pos (gibbs U) hs).1
  have hpos := (gaussian_density_contDiff_pos (gibbs U) hs).2
  have hgi := density_integrable_volume (gibbs U) hs
  have hg := applyHeat_spatial_contDiff h hr
  obtain ⟨C,hC,hD⟩ := bounded_heat_jet_window h hr le_rfl
  have hG (v : E) (x : E) : ‖directional g v x‖ ≤ C*‖v‖ :=
    ((fderiv ℝ g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD r ⟨le_rfl,le_rfl⟩ x).1 (norm_nonneg _))
  have hGG (v : E) (x : E) : ‖directional (directional g v) v x‖ ≤ C*‖v‖^2 := by
    have h' := (hg.fderiv_right (m:=1) (by norm_num)).differentiable_one x
    have hh := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h'.hasFDerivAt
    change HasFDerivAt (directional g v) _ x at hh
    have he : directional (directional g v) v x = fderiv ℝ (fderiv ℝ g) x v v :=
      congrFun (congrArg DFunLike.coe hh.fderiv) v
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ g) x v‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖*‖v‖)*‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (C*‖v‖)*‖v‖ := by gcongr; exact (hD r ⟨le_rfl,le_rfl⟩ x).2.1
      _ = _ := by ring
  have hGc (v : E) : ContDiff ℝ 1 (directional g v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg.fderiv_right (m:=1) (by norm_num))
  have hGGc (v : E) : Continuous (directional (directional g v) v) :=
    ((hGc v).fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const
  have ha (v : E) : Integrable (fun x => ρ x*directional g v x) volume := by
    refine (hgi.norm.const_mul (C*‖v‖)).mono'
      (hρ.continuous.mul (hGc v).continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (ρ x) _).le.trans
      ((mul_le_mul_of_nonneg_left (hG v x) (norm_nonneg _)).trans_eq (mul_comm ..))
  have hb (v : E) : Integrable (fun x => directional ρ v x*directional g v x) volume := by
    have h := heat_density_directional_integrable (gibbs U) hs v
    refine (h.norm.const_mul (C*‖v‖)).mono'
      (h.aestronglyMeasurable.mul (hGc v).continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (directional ρ v x) _).le.trans
      ((mul_le_mul_of_nonneg_left (hG v x) (norm_nonneg _)).trans_eq (mul_comm ..))
  have hc (v : E) : Integrable (fun x => ρ x*directional (directional g v) v x) volume := by
    refine (hgi.norm.const_mul (C*‖v‖^2)).mono'
      (hρ.continuous.mul (hGGc v)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (ρ x) _).le.trans
      ((mul_le_mul_of_nonneg_left (hGG v x) (norm_nonneg _)).trans_eq (mul_comm ..))
  have h := weighted_lipschitz_laplacian_ibp volume f hf hg (hρ.of_le (by norm_num)) ha hb hc
  have hflux (x : E) :
      2*f x*ρ x*fderiv ℝ g x (heatVelocity U s x) = -(f x*fderiv ℝ ρ x (gradient g x)) := by
    have h₁ : ρ x*fderiv ℝ g x (heatVelocity U s x) = -(fderiv ℝ g x (gradient ρ x))/2 := by
      calc
        _ = fderiv ℝ g x (ρ x • heatVelocity U s x) := by rw [map_smul,smul_eq_mul]
        _ = _ := by rw [actual_heat_flux_eq hi hs x,map_smul,smul_eq_mul]; ring
    have h₂ : fderiv ℝ g x (gradient ρ x) = fderiv ℝ ρ x (gradient g x) := by
      rw [← toDual_gradient (f:=g) (x:=x),← toDual_gradient (f:=ρ) (x:=x)]
      exact real_inner_comm _ _
    linear_combination (2*f x)*h₁ - (f x)*h₂
  simp_rw [hflux]
  simp only [mul_neg,integral_neg]
  linarith only [h]

end
end ColdStartV13.HeatDissipationSpatial

#assert_standard_axioms ColdStartV13.HeatDissipationSpatial.heat_density_directional_integrable
#print axioms ColdStartV13.HeatDissipationSpatial.heat_density_directional_integrable
#assert_standard_axioms ColdStartV13.HeatDissipationSpatial.heat_velocity_laplacian_cancel
#print axioms ColdStartV13.HeatDissipationSpatial.heat_velocity_laplacian_cancel
