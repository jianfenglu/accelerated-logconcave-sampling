import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatFlowVelocity

/-!
# Actual reference heat law solves the probability-flow continuity equation

This is the pointwise continuity equation for the actual reference density
at all positive times. The spatial flux is literally the smoothed density
times the manuscript score field. Uniqueness of measure-valued solutions
(and thus flow pushforward identification) is not asserted here.
-/
namespace ColdStartV13.HeatReferenceContinuity
open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation ColdStartV13.HeatFlowVelocity
open scoped ENNReal NNReal Topology RealInnerProductSpace Laplacian
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_heat_flux_eq {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (x : E) :
    density (gibbs U) t x • heatVelocity U t x =
      (-1/2:ℝ) • gradient (density (gibbs U) t) x := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  have h := gaussian_density_contDiff_pos (gibbs U) ht
  have hP : HasFDerivAt (heatPotential (gibbs U) t)
      (-(density (gibbs U) t x)⁻¹ • fderiv ℝ (density (gibbs U) t) x) x := by
    have hh := (Real.hasDerivAt_log (h.2 x).ne').comp_hasFDerivAt x
      (h.1.differentiable (by norm_num) x).hasFDerivAt
    simpa only [heatPotential,Function.comp_def,Pi.neg_apply,neg_smul] using! hh.neg
  apply (toDual ℝ E).injective
  rw [heatVelocity,ite_eq_left ht,map_smul,map_smul,map_smul,toDual_gradient,toDual_gradient,hP.fderiv,
    smul_smul,smul_smul]
  have he : (density (gibbs U) t x) * ((1/2:ℝ) * -(density (gibbs U) t x)⁻¹) = -1/2 := by
    field_simp [(h.2 x).ne']
  rw [mul_assoc,he]

/-- Divergence on the spatial coordinates of a vector field, using the
same standard orthonormal basis as the heat-equation Laplacian. -/
def divField (F : E → E) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (fun y => inner ℝ (F y) ((stdOrthonormalBasis ℝ E) i)) x ((stdOrthonormalBasis ℝ E) i)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem divField_gradient_eq_laplacian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    divField (gradient f) x = (Δ f) x := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  unfold divField
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : (fun y => inner ℝ (gradient f y) (b i)) =
      fun y => fderiv ℝ f y (b i) := funext fun y =>
    congrFun (congrArg DFunLike.coe (toDual_gradient (f := f) (x := y))) (b i)
  change fderiv ℝ (fun y => inner ℝ (gradient f y) (b i)) x (b i) = _
  rw [hh,iteratedFDeriv_two_apply]
  have hF := ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable_one x).hasFDerivAt)
  exact congrFun (congrArg DFunLike.coe hF.fderiv) (b i)

theorem reference_heat_solves_continuity {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => density (gibbs U) s x)
      (-divField (fun y => density (gibbs U) t y • heatVelocity U t y) x) t := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let f := density (gibbs U) t
  have hf : ContDiff ℝ 2 f := (gaussian_density_contDiff_pos (gibbs U) ht).1
  rw [show (fun y => f y • heatVelocity U t y) = (-1/2:ℝ) • gradient f from
    funext (actual_heat_flux_eq hi ht)]
  have hdiv : divField ((-1/2:ℝ) • gradient f) x = (-1/2:ℝ)*(Δ f) x := by
    rw [← divField_gradient_eq_laplacian hf]
    unfold divField
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := (stdOrthonormalBasis ℝ E) i
    have hh : (fun y => inner ℝ (gradient f y) e) = fun y => fderiv ℝ f y e := funext fun y =>
      congrFun (congrArg DFunLike.coe (toDual_gradient (f := f) (x := y))) e
    change fderiv ℝ (fun y => inner ℝ ((-1/2:ℝ) • gradient f y) e) x e =
      (-1/2:ℝ)*fderiv ℝ (fun y => inner ℝ (gradient f y) e) x e
    simp only [real_inner_smul_left]
    rw [show (fun y => (-1/2:ℝ)*inner ℝ (gradient f y) e) =
      (fun y => (-1/2:ℝ)*fderiv ℝ f y e) from funext fun y => by rw [congrFun hh y],hh]
    have hD := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable_one x).hasFDerivAt
    change HasFDerivAt (fun y => fderiv ℝ f y e) _ x at hD
    rw [hD.fderiv,(hD.const_mul (-1/2:ℝ)).fderiv,smul_apply,smul_eq_mul]
  rw [hdiv]
  convert gaussian_density_heat_PDE (gibbs U) ht x using 1
  ring

end
end ColdStartV13.HeatReferenceContinuity

#assert_standard_axioms ColdStartV13.HeatReferenceContinuity.actual_heat_flux_eq
#assert_standard_axioms ColdStartV13.HeatReferenceContinuity.reference_heat_solves_continuity
