import ColdStartV13.HeatRuleMoments
import ColdStartV13.HeatShortTimeDrops
import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.ConvexGibbsSecondMoment

/-! Exact Gibbs reference for the pre-noise kinetic phase, from the
manuscript's strongly log-concave prior. -/
namespace ColdStartV13.KineticPreNoiseGibbsRef
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatPosteriorLowerOnly ColdStartV13.HeatShortTimeDrops
open ColdStartV13.CurvatureBridge ColdStartV13.GibbsLowerCurvatureTransport
open ColdStartV13.GaussianConvolution ColdStartV13.ConvexGibbsSecondMoment
open scoped NNReal ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "kin_ref_checked%" kind:ident : term => do
  let mod := if kind.getId == `strongConvex_of_hessian then
    `ColdStartV13.GibbsLowerCurvatureTransport else `ColdStartV13.SmoothGibbsCurvature
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ kind.getId))

theorem heat_gibbs_strong_reference {W : E→ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) volume)
    {m₀ t : ℝ} (hm₀ : 0 < m₀) (hWsc : StrongConvexOn univ m₀ W) (ht : 0 < t) :
    ∃ U : E→ℝ, ContDiff ℝ 1 U ∧ StrongConvexOn univ (m₀/(1+m₀*t)) U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧
      (∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ t⁻¹*‖x-y‖) ∧
      MemLp id 2 (gibbs U) ∧ heatLaw (gibbs W) t = gibbs U := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  let r := Real.sqrt t
  let U := smoothedPotential (gibbs W) r
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hC : ContDiff ℝ 2 U := smoothedPotential_contDiff (gibbs W) hr
  have hH : HessianBounds U (m₀/(1+m₀*t)) (t⁻¹) := by
    intro x u
    constructor
    · simpa only [r,Real.sq_sqrt ht.le] using
        smoothed_gibbs_hessian_lowerOnly hW hIW hm₀.le hWsc hr x u
    · have he := posterior_hessian_eq (gibbs W) hr x u u
      rw [real_inner_self_eq_norm_sq,show r^2=t from Real.sq_sqrt ht.le] at he
      change fderiv ℝ (fderiv ℝ U) x u u ≤ _
      rw [he]
      exact sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg _))
  have hsc := (kin_ref_checked% strongConvex_of_hessian) hC hH
  let c : ℝ≥0 := ⟨t⁻¹,inv_nonneg.mpr ht.le⟩
  have hc : (c : ℝ) = t⁻¹ := rfl
  have hL : LipschitzWith c (fderiv ℝ U) :=
    (kin_ref_checked% fderiv_lipschitz) hC (by positivity) (inv_nonneg.mpr ht.le) hH
  obtain ⟨hi,hLaw⟩ := heatLaw_eq_gibbs_smoothed (gibbs W) ht
  have h₂ : MemLp (id : E→E) 2 (gibbs U) :=
    convex_gibbs_second_moment hC.continuous (hsc.convexOn (fun _ => by positivity)) hi
  refine ⟨U,hC.of_le (by norm_num),hsc,hi,?_,h₂,hLaw⟩
  intro x y
  have h := hL.dist_le_mul x y
  rw [hc,dist_eq_norm,dist_eq_norm] at h
  exact h

theorem preshifted_source_reference {W : E→ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) volume)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hWsc : StrongConvexOn univ m₀ W)
    {b : ℝ} (hb : b ∈ Icc (1/64 : ℝ) (1/32)) :
    ∃ (U : E→ℝ) (m₁ L₁ : ℝ),
      0 < m₁ ∧ m₁ ≤ L₁ ∧ ContDiff ℝ 1 U ∧ StrongConvexOn univ m₁ U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧
      (∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L₁*‖x-y‖) ∧ MemLp id 2 (gibbs U) ∧
      heatLaw (gibbs W) (1-b^2) = gibbs U := by
  let t := 1-b^2
  have hb0 : 0 ≤ b := (by norm_num : 0 ≤ (1/64:ℝ)).trans hb.1
  have ht : 0 < t := by
    have hbb := (sq_le_sq₀ hb0 (by norm_num : (0:ℝ) ≤ 1/32)).2 hb.2
    unfold t
    linarith
  have hp : 0 < 1+m₀*t := by positivity
  have hLe : m₀/(1+m₀*t) ≤ t⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ hp ht).mpr (by linarith)
  obtain ⟨U,hC,hSC,hI,hLip,h2,hEq⟩ := heat_gibbs_strong_reference hW hIW hm₀ hWsc ht
  exact ⟨U,m₀/(1+m₀*t),t⁻¹,div_pos hm₀ hp,hLe,hC,hSC,hI,hLip,h2,hEq⟩

end
end ColdStartV13.KineticPreNoiseGibbsRef

#print axioms ColdStartV13.KineticPreNoiseGibbsRef.preshifted_source_reference
