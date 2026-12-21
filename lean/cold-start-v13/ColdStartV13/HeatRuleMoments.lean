import ColdStartV13.HeatPosteriorLowerOnly
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.HeatNoiseScore
import ColdStartV13.TwoNoiseScoreProjection
import ColdStartV13.PosteriorMoments

/-! The position-score moment needed by the physical two-noise estimate. -/
namespace ColdStartV13.HeatRuleMoments
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatNoiseScore ColdStartV13.HeatEquation ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorLowerOnly ColdStartV13.GaussianConvolution
open ColdStartV13.CurvatureBridge ColdStartV13.TwoNoiseScoreProjection
open scoped ENNReal NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "heat_moment_atom%" nm:ident : term => do
  let mod := if nm.getId == `fderiv_lipschitz then `ColdStartV13.SmoothGibbsCurvature
    else `ColdStartV13.PosteriorMoments
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

/-- The actual positive-time Gibbs score is globally Lipschitz even when
the convex input potential is merely continuous. -/
theorem heatLogScore_lipschitz {W : E→ℝ} {h v : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn Set.univ h W) (hv : 0 < v) :
    LipschitzWith (⟨v⁻¹,inv_nonneg.mpr hv.le⟩ : ℝ≥0) (logDensityScore (gibbs W) v) := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let r := Real.sqrt v
  let F := smoothedPotential (gibbs W) r
  have hr := Real.sqrt_pos.mpr hv
  have hC : ContDiff ℝ 2 F := smoothedPotential_contDiff (gibbs W) hr
  have hH : HessianBounds F (h/(1+h*v)) (v⁻¹) := by
    intro x u
    constructor
    · simpa only [r,Real.sq_sqrt hv.le] using
        smoothed_gibbs_hessian_lowerOnly hW hIW hh hsc hr x u
    · have he := posterior_hessian_eq (gibbs W) hr x u u
      rw [real_inner_self_eq_norm_sq,show r^2=v from Real.sq_sqrt hv.le] at he
      change fderiv ℝ (fderiv ℝ F) x u u ≤ _
      rw [he]
      exact sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg u))
  have hLip := (heat_moment_atom% fderiv_lipschitz) hC
    (show 0 ≤ h/(1+h*v) by positivity) (inv_nonneg.mpr hv.le) hH
  have hEq : (fun y => Real.log (density (gibbs W) v y)) = -F := by
    funext y
    simp only [F, r, density, HeatEquation.prefactor, normalizer, weight, smoothedPotential,
      Real.sq_sqrt hv.le, norm_sub_rev y, Pi.neg_apply,neg_neg]
  have hSc : (logDensityScore (gibbs W) v) =
      fun x => (toDual ℝ E).symm (-(fderiv ℝ F x)) := by
    funext x
    rw [logDensityScore,hEq,fderiv_neg]
  rw [hSc]
  have hD : LipschitzWith 1 (fun L : E→L[ℝ] ℝ => (toDual ℝ E).symm (-L)) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [(toDual ℝ E).symm.isometry.dist_eq,dist_neg_neg,NNReal.coe_one,one_mul]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc
    _ ≤ ((1 : ℝ≥0) : ℝ) * dist (fderiv ℝ F x) (fderiv ℝ F y) :=
      hD.dist_le_mul (fderiv ℝ F x) (fderiv ℝ F y)
    _ = _ := one_mul _
    _ ≤ _ := hLip.dist_le_mul x y

/-- The manuscript's second position moment already implies L² of the raw
Gaussian relative score on the actual product. -/
theorem rawRelativeScore_memLp (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : MemLp (Prod.fst : E×E→E) 2 ρ) {q : Measure E} {v : ℝ} {L : ℝ≥0}
    (hS : LipschitzWith L (logDensityScore q v)) :
    MemLp (rawRelativeScore v (logDensityScore q v)) 2 (ρ.prod (stdGaussian E)) := by
  let Γ := stdGaussian E
  let μ := ρ.prod Γ
  let Y := fun z : (E×E)×E => (earlyPhase v z).1
  have hG : MemLp (id : E→E) 2 Γ := IsGaussian.memLp_two_id
  have hY : MemLp Y 2 μ := (hX.comp_fst Γ).add ((hG.comp_snd ρ).const_smul (Real.sqrt v))
  have hYm : Continuous Y := by unfold Y earlyPhase; fun_prop
  let P := μ.map Y
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hYm.measurable.aemeasurable).2 inferInstance
  have hP : MemLp (id : E→E) 2 P := (memLp_map_measure_iff
    stronglyMeasurable_id.aestronglyMeasurable hYm.measurable.aemeasurable).2 hY
  have hLp := (heat_moment_atom% lipschitz_memLp_of_id) hS hP
  have hL : MemLp (fun z => logDensityScore q v (Y z)) 2 μ :=
    (memLp_map_measure_iff hLp.aestronglyMeasurable hYm.measurable.aemeasurable).1 hLp
  exact ((hG.comp_snd ρ).const_smul (-(Real.sqrt v)⁻¹)).sub hL

end
end ColdStartV13.HeatRuleMoments
