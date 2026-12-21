import ColdStartV13.VisitFreshSameTapeTaylor
namespace ColdStartV13.VisitFreshPullbackRadius
open MeasureTheory ProbabilityTheory Real
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
/-- Center-uniform moment for the true pulled-back target, obtained from its actual
same-tape comparator. No moment or location of the target itself is assumed. -/
theorem pullback_radius (γ : Measure F) [IsGaussian γ] (θ : F ≃ᵐ F)
    {L : NNReal} (hinv : LipschitzWith L θ.symm) (T : F→F) (hT : Measurable T)
    (hfit : MemLp (fun a=>T a-θ a) 2 γ) {D : ℝ}
    (hD : (∫ a, ‖T a-θ a‖^2 ∂γ)≤D) :
    (∫ a, ‖a‖ ∂(γ.map T).map θ.symm) ≤ (∫ a : F, ‖a‖ ∂γ)+(L:ℝ)*(1+D) := by
  let Y := fun a=>θ.symm (T a)
  let δ := fun a=>‖T a-θ a‖
  have hy : Measurable Y := θ.symm.measurable.comp hT
  have hδ : MemLp δ 2 γ := hfit.norm
  have hδI : Integrable (fun a=>δ a^2) γ := hfit.integrable_norm_pow'
  have hγI : Integrable (fun a : F=>‖a‖) γ := (IsGaussian.integrable_id (μ:=γ)).norm
  have hM := hγI.add (((integrable_const (μ:=γ) (1:ℝ)).add hδI).const_mul (L:ℝ))
  have hp (a : F) : ‖Y a‖ ≤ ‖a‖+(L:ℝ)*(1+δ a^2) := by
    have hl : ‖Y a-a‖≤(L:ℝ)*δ a := by
      simpa only [Y,δ,MeasurableEquiv.symm_apply_apply] using hinv.norm_sub_le (T a) (θ a)
    have hb : δ a ≤ 1+δ a^2 := by nlinarith only [sq_nonneg (δ a-1/2)]
    exact (norm_le_norm_add_norm_sub' _ a).trans (add_le_add le_rfl (hl.trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg)))
  have hi : Integrable (fun a=>‖Y a‖) γ := hM.mono' hy.norm.aestronglyMeasurable (by
    filter_upwards with a
    change ‖‖Y a‖‖ ≤ ‖a‖+(L:ℝ)*(1+δ a^2)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hp a)
  rw [Measure.map_map θ.symm.measurable hT]
  change (∫ a, ‖a‖ ∂γ.map Y) ≤ _
  rw [integral_map hy.aemeasurable (show AEStronglyMeasurable (fun a : F=>‖a‖) (γ.map Y) from continuous_norm.aestronglyMeasurable)]
  change (∫ a, ‖Y a‖ ∂γ) ≤ _
  have h := integral_mono hi hM hp
  change (∫ a, ‖Y a‖ ∂γ) ≤ ∫ a, ‖a‖ + (L:ℝ)*(1+δ a^2) ∂γ at h
  rw [integral_add hγI (show Integrable (fun a=>(L:ℝ)*(1+δ a^2)) γ from ((integrable_const (μ:=γ) (1:ℝ)).add hδI).const_mul (L:ℝ)),
    integral_const_mul,integral_add (integrable_const (μ:=γ) (1:ℝ)) hδI,integral_const,probReal_univ,one_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hD) L.coe_nonneg))
#print axioms pullback_radius
end
end ColdStartV13.VisitFreshPullbackRadius

