import ColdStartV13.HeatRuleMoments
import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.ConvexGibbsSecondMoment
import ColdStartV13.ModerateInitializationEntropy

/-! The exact reference J used by the moderate source branch satisfies the
curvature, smoothness, and moment assumptions of the kinetic lemma. -/
namespace ColdStartV13.KineticUnitReference
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatPosteriorLowerOnly
open ColdStartV13.CurvatureBridge ColdStartV13.GibbsLowerCurvatureTransport
open ColdStartV13.GaussianConvolution ColdStartV13.ConvexGibbsSecondMoment
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.HeatEquation
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "kin_unit_checked%" kind:ident : term => do
  let mod := if kind.getId == `strongConvex_of_hessian then
    `ColdStartV13.GibbsLowerCurvatureTransport else `ColdStartV13.SmoothGibbsCurvature
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ kind.getId))

theorem actual_unit_reference {W : E→ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) volume)
    {α : ℝ} (hα : 0 < α) (hSC : StrongConvexOn univ α W) :
    let V := J W
    ContDiff ℝ 1 V ∧ Integrable (fun x => Real.exp (-V x)) volume ∧
      StrongConvexOn univ (α/(1+α)) V ∧ LipschitzWith 1 (fderiv ℝ V) ∧
      MemLp id 2 (gibbs V) ∧ heatLaw (gibbs W) 1 = gibbs V := by
  intro V
  let π := gibbs W
  let : IsProbabilityMeasure π := gibbs_probability hIW
  have hV : V = smoothedPotential π 1 := by
    funext x
    change J W x = smoothedPotential (gibbs W) 1 x
    unfold J smoothedPotential density prefactor normalizer weight
    simp only [one_pow,norm_sub_rev]
  have hC : ContDiff ℝ 2 V := hV ▸ smoothedPotential_contDiff π one_pos
  have hH : HessianBounds V (α/(1+α)) 1 := by
    rw [hV]
    intro x u
    constructor
    · simpa only [one_pow,mul_one] using
        smoothed_gibbs_hessian_lowerOnly hW hIW hα.le hSC (r:=1) one_pos x u
    · have he := posterior_hessian_eq π (r:=1) one_pos x u u
      simp only [real_inner_self_eq_norm_sq,one_pow,inv_one,one_mul] at he
      rw [he,one_mul]
      exact sub_le_self _ (covarianceBilin_self_nonneg _)
  have hsc := (kin_unit_checked% strongConvex_of_hessian) hC hH
  have hLip : LipschitzWith 1 (fderiv ℝ V) :=
    (kin_unit_checked% fderiv_lipschitz) hC (by positivity) zero_le_one hH
  have hI : Integrable (fun x => Real.exp (-V x)) volume := by
    have hp : ∀ x, 0 < density π 1 x := (gaussian_density_contDiff_pos π one_pos).2
    have hEq : (fun x => Real.exp (-V x)) = density π 1 := by
      funext x
      change Real.exp (-(-Real.log (density π 1 x))) = _
      rw [neg_neg,Real.exp_log (hp x)]
    rw [hEq]
    exact (heat_potential_density hIW).1
  exact ⟨hC.of_le (by norm_num),hI,hsc,hLip,
    convex_gibbs_second_moment hC.continuous (hsc.convexOn (fun _ => by positivity)) hI,
    (heat_potential_density hIW).2.2⟩

end
end ColdStartV13.KineticUnitReference

#print axioms ColdStartV13.KineticUnitReference.actual_unit_reference
