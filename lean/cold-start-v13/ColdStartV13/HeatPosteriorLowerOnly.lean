import ColdStartV13.GibbsFourthMoment
import ColdStartV13.GibbsMode
import ColdStartV13.GibbsPoincareLowerOnly
import ColdStartV13.HeatPosteriorUpper

/-!
# Exact lower heat dissipation with a lower-curvature-only reference

The actual posterior of a continuous h-strongly convex Gibbs reference
has curvature h+1/v. Sharp Gibbs Poincaré on its linear test gives the
covariance bound, so the previously proved posterior entropy lower
bound no longer needs a supplied smoothed-Hessian hypothesis.
-/

namespace ColdStartV13.HeatPosteriorLowerOnly

open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsPoincareLowerOnly
open ColdStartV13.GibbsMode ColdStartV13.GibbsFourthMoment
open ColdStartV13.GaussianConvolution ColdStartV13.HeatPosteriorUpper ColdStartV13.HeatEntropyDrop
open ColdStartV13.HeatTail
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact posterior covariance contraction for any continuous lower-curvature
reference Gibbs law. All posterior moments needed by Poincaré are derived
from the strictly positive posterior curvature. -/
theorem posterior_covariance_le_lowerOnly {W : E → ℝ} {h r : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hr : 0 < r) (y u : E) :
    covarianceBilin (posterior (gibbs W) r y) u u ≤
      (h+(r^2)⁻¹)⁻¹*‖u‖^2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let V := posteriorPotential W (r^2) y
  let m := h+(r^2)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have hV : Continuous V :=
    hW.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hVsc : StrongConvexOn univ m V := posteriorPotential_strongConvexOn W hsc _ _
  have hVeq : posterior (gibbs W) r y = gibbs V :=
    GaussianGibbsIBP.posterior_eq_gibbs_precision W hIW r y
  obtain ⟨z,hz⟩ := exists_strongConvexMode hm hV hVsc
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability (gibbs_integrable_of_mode hm hVsc hV z hz)
  have hX : MemLp (id : E → E) 2 (gibbs V) :=
    (gibbs_fourth_moment_of_mode hm hV hVsc z hz).mono_exponent (by norm_num)
  let f : E →L[ℝ] ℝ := innerSL ℝ u
  have hDf : gradient (f : E → ℝ) = fun _ => u := by
    funext x
    change (toDual ℝ E).symm (fderiv ℝ f x) = u
    rw [f.hasFDerivAt.fderiv]
    exact (toDual ℝ E).symm_apply_apply u
  have hF : MemLp (f : E → ℝ) 2 (gibbs V) := by
    change MemLp (fun x => inner ℝ u x) 2 (gibbs V)
    exact hX.const_inner u
  have hG : MemLp (gradient (f : E → ℝ)) 2 (gibbs V) := hDf.symm ▸ memLp_const u
  have hp := gibbs_poincare_of_strongConvex hm hV hVsc z hz f.contDiff hF hG
  rw [hVeq, covarianceBilin_apply_eq_cov hX]
  change covariance f f (gibbs V) ≤ _
  rw [covariance_self hF.aemeasurable]
  simpa only [hDf,integral_const,probReal_univ,one_smul] using hp

/-- The genuine Gaussian-smoothed Hessian has the exact lower bound,
including the h=0 log-concave case, with no smoothness of the input. -/
theorem smoothed_gibbs_hessian_lowerOnly {W : E → ℝ} {h r : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hr : 0 < r) (y u : E) :
    h/(1+h*r^2)*‖u‖^2 ≤ fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs W) r)) y u u := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  have hC := posterior_covariance_le_lowerOnly hW hIW hh hsc hr y u
  rw [posterior_hessian_eq (gibbs W) hr,real_inner_self_eq_norm_sq]
  have hc : 0 < h+(r^2)⁻¹ := by positivity
  have hd : 0 < 1+h*r^2 := by positivity
  have hb : h/(1+h*r^2)*‖u‖^2 =
      ‖u‖^2/r^2-((h+(r^2)⁻¹)⁻¹*‖u‖^2)/r^4 := by
    field_simp [hc.ne',hd.ne',hr.ne']
    ring
  rw [hb]
  have hc4 := div_le_div_of_nonneg_right hC (show 0 ≤ r^4 by positivity)
  have hle := sub_le_sub_left hc4 (‖u‖^2/r^2)
  simpa only [div_eq_mul_inv,mul_comm] using hle

/-- Original lower heat-dissipation coefficient for every probability
numerator, continuous h-strongly convex Gibbs reference (including h=0),
and finite initial KL. Output Fisher is finite. No prior moments are used. -/
theorem ct_heat_lowerOnly (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h v : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hv : 0 < v)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    observedFisher p (gibbs W) (Real.sqrt v) ≠ ∞ ∧
    (1+h*v)*v/2 * (observedFisher p (gibbs W) (Real.sqrt v)).toReal ≤
      (klDiv p (gibbs W)).toReal -
        (klDiv (heatLaw p v) (heatLaw (gibbs W) v)).toReal := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  have hr := Real.sqrt_pos.mpr hv
  have h := ct_heat_lower p (gibbs W) hr hh (smoothed_gibbs_hessian_lowerOnly hW hIW hh hsc hr) hK
  simpa only [Real.sq_sqrt hv.le,observedLaw_eq_map,heatLaw] using h

end
end ColdStartV13.HeatPosteriorLowerOnly
