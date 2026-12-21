import ColdStartV13.ModerateInitializationMoments
import ColdStartV13.HeatPosteriorScoreMean

/-!
# Actual posterior force growth for the weighted maximum

The proof uses the already verified Gaussian-posterior integration by
parts. The bounds involve the actual normalized density, a true
positive observation radius, and no smoothness stronger than C¹,¹.
-/
namespace ColdStartV13.VisitPosteriorGrowth

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.HeatPosteriorScoreMean ColdStartV13.PosteriorMoments
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_rms%" : term => do
  let mod := `ColdStartV13.ModerateInitializationMoments
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `integrable_norm_le_rms))

def posteriorForce (F : E → ℝ) (r : ℝ) (x : E) : E :=
  gradient (fun y => -Real.log (density (gibbs F) (r^2) y)) x

/-- Sharp radius scaling with a convenient factor two in the growth
constant; these are the force estimates needed in §5. -/
theorem posterior_force_growth {F : E → ℝ} (hF : Differentiable ℝ F)
    {a : ℝ≥0} (ha₁ : a ≤ 1) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hSC : StrongConvexOn univ α F) (hmode : ∀ x, F 0 ≤ F x)
    (hLip : LipschitzWith a (gradient F)) (x : E) :
    ‖posteriorForce F r x‖ ≤ 2*(a:ℝ)*(‖x‖+√(Module.finrank ℝ E:ℝ)) ∧
    ‖posteriorForce F r x-gradient F x‖ ≤ (a:ℝ)*r*(‖x‖+2*√(Module.finrank ℝ E:ℝ)) := by
  let d : ℝ := Module.finrank ℝ E
  let J := fun y => -Real.log (density (gibbs F) (r^2) y)
  have hd : 0 ≤ d := by unfold d; positivity
  have ha1 : (a:ℝ) ≤ 1 := by exact_mod_cast ha₁
  have hL := lipschitz_fderiv_of_gradient hLip
  have hd0 : fderiv ℝ F 0 = 0 :=
    ((show IsMinOn F univ (0:E) from fun z _ => hmode z).isLocalMin univ_mem).fderiv_eq_zero
  have hD (z : E) : ‖fderiv ℝ F z‖ ≤ (a:ℝ)*‖z‖ := by
    simpa only [dist_eq_norm,hd0,sub_zero] using hL.dist_le_mul z 0
  have hi := gibbs_integrable_of_mode hα hSC hF.continuous 0 hmode
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  let P := posterior (gibbs F) (r^2) x
  have he : P = GaussianConvolution.posterior (gibbs F) r x := rfl
  obtain ⟨hP,hX⟩ := position_memLp (gibbs F) hr x
  rw [← he] at hP hX
  let : IsProbabilityMeasure P := hP
  have hG : MemLp (fderiv ℝ F) 2 P := hL.comp_memLp hd0 hX
  have hDx : MemLp (fun z : E => z-x) 2 P := hX.sub (memLp_const x)
  have hm (z y : E) : 0 ≤ (fderiv ℝ F z-fderiv ℝ F y) (z-y) := by
    have h := ProxEllipsoid.strong_gradient_monotone hSC hF y z
    rw [inner_sub_left,inner_gradient_left,inner_gradient_left] at h
    exact (mul_nonneg hα.le (sq_nonneg _)).trans h
  have h := posterior_radial_second_le hF hL hm hi (sq_pos_of_pos hr) x
  change (∫ z, ‖z-x‖^2 ∂P) ≤ 2*r^2*d + (r^2)^2*‖fderiv ℝ F x‖^2 at h
  have hx₁ : ‖fderiv ℝ F x‖ ≤ ‖x‖ :=
    (hD x).trans (mul_le_of_le_one_left (norm_nonneg _) ha1)
  have hSq : (r^2)^2*‖fderiv ℝ F x‖^2 ≤ r^2*‖x‖^2 := by
    have hR : (r^2)^2 ≤ r^2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr.le hr₁ (by decide)
    exact mul_le_mul hR (pow_le_pow_left₀ (norm_nonneg _) hx₁ 2) (by positivity) (by positivity)
  have hGrow : (∫ z, ‖z-x‖^2 ∂P) ≤ (r*(‖x‖+2*√d))^2 := by
    have hR : 0 ≤ r^2 * (4*‖x‖*√d+2*d) := by positivity
    have hEq : (r*(‖x‖+2*√d))^2 = 2*r^2*d + r^2*‖x‖^2+r^2*(4*‖x‖*√d+2*d) := by
      linear_combination 4*r^2*(Real.sq_sqrt hd)
    linarith only [h,hSq,hR,hEq]
  have hNormI : (∫ z, ‖z-x‖ ∂P) ≤ r*(‖x‖+2*√d) := by
    refine ((checked_rms%) hDx).trans ?_
    have hh := Real.sqrt_le_sqrt hGrow
    rwa [Real.sqrt_sq (by positivity)] at hh
  have hForce (v : E) : fderiv ℝ J x v = ∫ z, fderiv ℝ F z v ∂P := by
    have he := gaussian_logScore_eq_posterior_mean hF hL hi (sq_pos_of_pos hr) x v
    rw [integral_neg] at he
    let f := fun y => Real.log (density (gibbs F) (r^2) y)
    change fderiv ℝ (-f) x v = _
    change fderiv ℝ f x v = -(∫ z, fderiv ℝ F z v ∂P) at he
    rw [fderiv_neg,neg_apply,he,neg_neg]
  have hErr : ‖fderiv ℝ J x-fderiv ℝ F x‖ ≤ (a:ℝ)*r*(‖x‖+2*√d) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hV : Integrable (fun z => fderiv ℝ F z v) P := (hG.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)).integrable (by norm_num)
    have hh : (fderiv ℝ J x-fderiv ℝ F x) v =
        ∫ z, fderiv ℝ F z v-fderiv ℝ F x v ∂P := by
      rw [sub_apply,hForce v,integral_sub hV (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [hh]
    calc
      _ ≤ ∫ z, ‖fderiv ℝ F z v-fderiv ℝ F x v‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ((a:ℝ)*‖v‖)*‖z-x‖ ∂P := integral_mono
        ((hV.sub (integrable_const _)).norm) ((hDx.norm.integrable (by norm_num)).const_mul _)
        (fun z => by
          have hh := (fderiv ℝ F z-fderiv ℝ F x).le_opNorm v
          rw [sub_apply] at hh
          have hh' := hL.norm_sub_le z x
          exact hh.trans ((mul_le_mul_of_nonneg_right hh' (norm_nonneg _)).trans_eq (by ring)))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hNormI (by positivity)).trans_eq (by ring)
  have hQ : ‖fderiv ℝ J x‖ ≤ 2*(a:ℝ)*(‖x‖+√d) := by
    have hh : ‖fderiv ℝ J x‖ ≤ ‖fderiv ℝ J x-fderiv ℝ F x‖+‖fderiv ℝ F x‖ := by
      have h := norm_add_le (fderiv ℝ J x-fderiv ℝ F x) (fderiv ℝ F x)
      rwa [sub_add_cancel] at h
    have hR : (a:ℝ)*r*(‖x‖+2*√d) ≤ (a:ℝ)*(‖x‖+2*√d) := by
      calc
        _ = r*((a:ℝ)*(‖x‖+2*√d)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hr₁
    linarith only [hh,hErr,hD x,hR]
  have he1 : ‖posteriorForce F r x‖ = ‖fderiv ℝ J x‖ := by
    change ‖gradient J x‖ = _
    rw [← toDual_gradient,LinearIsometryEquiv.norm_map]
  have he2 : ‖posteriorForce F r x-gradient F x‖ = ‖fderiv ℝ J x-fderiv ℝ F x‖ := by
    change ‖gradient J x-gradient F x‖ = _
    rw [← toDual_gradient,← toDual_gradient,← map_sub,LinearIsometryEquiv.norm_map]
  exact ⟨he1.trans_le hQ,he2.trans_le hErr⟩

/-- The center and force envelope is a simultaneous maximum bound:
finite accumulation of the affine contributions has not replaced
the circular force dependence by a premise. -/
theorem center_force_accumulation {x Q B S a M : ℝ}
    (hB : 0 ≤ B) (hS : 0 ≤ S) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hSM : 2*a*S ≤ 1/2) (hX : x ≤ B*M+S*Q) (hQ : Q ≤ 2*a*(x+M)) :
    x ≤ (2*B+1)*M ∧ Q ≤ 4*a*(B+1)*M := by
  by_cases hx0 : 0 ≤ x
  · have h := mul_le_mul_of_nonneg_left hQ hS
    have hh := mul_le_mul_of_nonneg_right hSM (add_nonneg hx0 hM)
    have hxb : x ≤ (2*B+1)*M := by nlinarith only [hX,h,hh]
    have hqb := mul_le_mul_of_nonneg_left hxb (show 0 ≤ 2*a by positivity)
    exact ⟨hxb,by nlinarith only [hQ,hqb]⟩
  · have hh : x ≤ (2*B+1)*M := le_trans (le_of_not_ge hx0) (by positivity)
    have hq := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*a by positivity)
    exact ⟨hh,by nlinarith only [hQ,hq]⟩

end
end ColdStartV13.VisitPosteriorGrowth
