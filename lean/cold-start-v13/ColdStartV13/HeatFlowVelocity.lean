import ColdStartV13.HeatMixedJets
import ColdStartV13.HeatPosteriorScoreMean
import ColdStartV13.HeatPosteriorUpper
import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.GibbsMode
import ColdStartV13.PosteriorWeakIBP
import ColdStartV13.FisherZeroGibbs

/-!
# The reference heat probability-flow velocity (including time zero)

Here the reference potential is convex C¹,¹ and normalizable; no positive
lower curvature is needed. The exact smoothed Hessian lies in [0,L]:
posterior Poincaré gives the lower bound, and the actual weak second
Hessian representation gives the upper bound. The velocity is half
the smoothed negative log density gradient, with its continuous
right-time zero extension equal to half the input gradient.
-/
namespace ColdStartV13.HeatFlowVelocity
open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.GibbsMode
open ColdStartV13.HeatEquation ColdStartV13.HeatPosteriorUpper
open ColdStartV13.GibbsPoincareLowerOnly ColdStartV13.PosteriorMoments
open ColdStartV13.PosteriorWeakIBP ColdStartV13.FisherZeroGibbs
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open Lean Elab Term Meta in
local elab "heat_checked_private%" ns:ident nm:ident : term => do
  let mod := `ColdStartV13 ++ ns.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

/-- Actual normalized negative log density from the heat-convolution law. -/
def heatPotential (p : Measure E) (t : ℝ) (x : E) :=
  -Real.log (density p t x)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
theorem heatPotential_eq_smoothed (p : Measure E) {t : ℝ} (ht : 0 < t) :
    heatPotential p t = smoothedPotential p (Real.sqrt t) := by
  funext y
  simp only [heatPotential,density,HeatEquation.prefactor,normalizer,weight,smoothedPotential,
    Real.sq_sqrt ht.le,norm_sub_rev y]

omit [Nontrivial E] in
private theorem posterior_covariance_le_convex {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (Set.univ : Set E) U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y v : E) :
    covarianceBilin (GaussianConvolution.posterior (gibbs U) r y) v v ≤ r^2*‖v‖^2 := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let W := posteriorPotential U (r^2) y
  let q := GaussianConvolution.posterior (gibbs U) r y
  have hW : Continuous W := (posteriorPotential_contDiff U hU (r^2) y).continuous
  have hsc0 : StrongConvexOn (univ : Set E) 0 U := by
    rw [strongConvexOn_iff_convex]
    simpa using hconv
  have hs : StrongConvexOn (univ : Set E) (r^2)⁻¹ W := by
    simpa only [zero_add] using posteriorPotential_strongConvexOn U hsc0 (r^2) y
  have hp : 0 < (r^2)⁻¹ := by positivity
  have he : q = gibbs W := by
    simpa only [Real.sqrt_sq hr.le] using posterior_eq_gibbs_potential U hi (sq_pos_of_pos hr) y
  have hxq : MemLp (id : E → E) 2 q := (PosteriorMoments.position_memLp (gibbs U) hr y).2
  have hxW : MemLp (id : E → E) 2 (gibbs W) := he ▸ hxq
  let f (x : E) := inner ℝ v x
  have hf : ContDiff ℝ 1 f := (innerSL ℝ v).contDiff
  have hF : MemLp f 2 (gibbs W) := hxW.const_inner v
  have hgrad : gradient f = fun _ => v := by
    funext x
    apply (toDual ℝ E).injective
    rw [toDual_gradient]
    exact (innerSL ℝ v).hasFDerivAt.fderiv
  obtain ⟨x₀,hmode⟩ := exists_strongConvexMode hp hW hs
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability (gibbs_integrable_of_mode hp hs hW x₀ hmode)
  change covarianceBilin q v v ≤ _
  rw [he, covarianceBilin_apply_eq_cov hxW, covariance_self hF.aemeasurable]
  have hdf : MemLp (gradient f) 2 (gibbs W) := hgrad.symm ▸ memLp_const v
  have H := gibbs_poincare_of_strongConvex hp hW hs x₀ hmode hf hF hdf
  rw [hgrad,integral_const,probReal_univ,one_smul,inv_inv] at H
  exact H

omit [Nontrivial E] in
theorem convex_heat_hessian {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (heatPotential (gibbs U) t) ∧
      HessianBounds (heatPotential (gibbs U) t) 0 L := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  rw [heatPotential_eq_smoothed (gibbs U) ht]
  refine ⟨smoothedPotential_contDiff (gibbs U) hr, fun y v => ⟨?_,?_⟩⟩
  · rw [zero_mul,posterior_hessian_eq (gibbs U) hr,real_inner_self_eq_norm_sq,sub_nonneg]
    have h := mul_le_mul_of_nonneg_left (posterior_covariance_le_convex hU hconv hi hr y v)
      (inv_nonneg.mpr (pow_nonneg hr.le 4))
    have he : (r^4)⁻¹*(r^2*‖v‖^2) = (r^2)⁻¹*‖v‖^2 := by field_simp
    exact h.trans_eq he
  · let q := GaussianConvolution.posterior (gibbs U) r y
    have hq0 := PosteriorMoments.position_memLp (gibbs U) hr y
    let : IsProbabilityMeasure q := hq0.1
    obtain ⟨hAE,he⟩ := genuine_posterior_second_hessian hU hLip hi hr y v v
    let D (x : E) := fderiv ℝ (fderiv ℝ U) x v v
    have hnone (x : E) : ‖D x‖ ≤ (L:ℝ)*‖v‖^2 := by
      have h1 := (fderiv ℝ (fderiv ℝ U) x v).le_opNorm v
      have h2 := (fderiv ℝ (fderiv ℝ U) x).le_opNorm v
      have h3 := norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := x)
      dsimp only [D]
      calc ‖(fderiv ℝ (fderiv ℝ U) x v) v‖ ≤ ‖fderiv ℝ (fderiv ℝ U) x v‖*‖v‖ := h1
       _ ≤ ((L:ℝ)*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right
         (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _)
       _ = (L:ℝ)*‖v‖^2 := by ring
    have hDm : Measurable D := (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ U) v)
    have hI : Integrable D q := Integrable.of_bound hDm.aestronglyMeasurable _ (Eventually.of_forall hnone)
    have hvI : (∫ x, D x ∂q) ≤ (L:ℝ)*‖v‖^2 := by
      have H := integral_mono hI (integrable_const ((L:ℝ)*‖v‖^2)) fun x =>
        (Real.le_norm_self _).trans (hnone x)
      simpa only [integral_const, probReal_univ,one_smul] using H
    have hCov : 0 ≤ covariance (fun x => fderiv ℝ U x v) (fun x => fderiv ℝ U x v) q := by
      rw [covariance_self (hLip.continuous.clm_apply continuous_const).measurable.aemeasurable]
      exact variance_nonneg _ _
    change fderiv ℝ (fderiv ℝ (smoothedPotential (GaussianGibbsIBP.gibbs U) r)) y v v ≤ _
    rw [he]
    change (∫ x, D x ∂q) - covariance (fun x => fderiv ℝ U x v) (fun x => fderiv ℝ U x v) q ≤ _
    linarith only [hvI,hCov]

/-- The manuscript vector field, extended at the initial time by ∇U/2. -/
def heatVelocity (U : E → ℝ) (t : ℝ) (x : E) : E :=
  if 0 < t then (1/2:ℝ) • gradient (heatPotential (gibbs U) t) x
  else (1/2:ℝ) • gradient U x

omit [Nontrivial E] in
theorem heatVelocity_spatial_lipschitz {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) (t : ℝ) :
    LipschitzWith (L/2) (heatVelocity U t) := by
  have hh (F : E → ℝ) (hF : LipschitzWith L (fderiv ℝ F)) :
      LipschitzWith (L/2) (fun x => (1/2:ℝ) • gradient F x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
    have h := hF.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at h
    have he : ‖gradient F x-gradient F y‖ = ‖fderiv ℝ F x-fderiv ℝ F y‖ := by
      rw [← (toDual ℝ E).norm_map (gradient F x-gradient F y),map_sub,toDual_gradient,toDual_gradient]
    rw [he, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq (by norm_num; ring)
  by_cases ht : 0 < t
  · obtain ⟨hP,hH⟩ := convex_heat_hessian hU hconv hLip hi ht
    have hPL := (heat_checked_private% SmoothGibbsCurvature fderiv_lipschitz) hP
      (by norm_num : 0 ≤ (0:ℝ)) L.coe_nonneg hH
    rw [show heatVelocity U t = fun x => (1/2:ℝ) • gradient (heatPotential (gibbs U) t) x from
      funext fun x => by simp only [heatVelocity,ite_eq_left ht]]
    exact hh _ hPL
  · rw [show heatVelocity U t = fun x => (1/2:ℝ) • gradient U x from
      funext fun x => by simp only [heatVelocity,ite_eq_right ht]]
    exact hh U hLip

omit [Nontrivial E] in
theorem heatVelocity_monotone {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) (t : ℝ) (x y : E) :
    0 ≤ inner ℝ (heatVelocity U t x-heatVelocity U t y) (x-y) := by
  have hU0 : StrongConvexOn (univ : Set E) 0 U := by
    rw [strongConvexOn_iff_convex]
    simpa using hconv
  have hmono (F : E → ℝ) (hF : Differentiable ℝ F)
      (hc : StrongConvexOn Set.univ 0 F) :
      0 ≤ inner ℝ ((1/2:ℝ) • gradient F x-(1/2:ℝ) • gradient F y) (x-y) := by
    rw [← smul_sub,real_inner_smul_left,inner_sub_left]
    refine mul_nonneg (by norm_num) ?_
    have h := monotone_fderiv_of_strongConvexOn (by norm_num : 0 ≤ (0:ℝ)) hF hc x y
    rwa [sub_apply, ← toDual_gradient (f := F) (x := x), ← toDual_gradient (f := F) (x := y)] at h
  by_cases ht : 0 < t
  · obtain ⟨hP,hH⟩ := convex_heat_hessian hU hconv hLip hi ht
    have hsc := (heat_checked_private% GibbsLowerCurvatureTransport strongConvex_of_hessian) hP hH
    simpa [heatVelocity, ht] using hmono _ (hP.differentiable (by norm_num)) hsc
  · simpa [heatVelocity,ht] using hmono U hU.differentiable_one hU0

end
end ColdStartV13.HeatFlowVelocity
