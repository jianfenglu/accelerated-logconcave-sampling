import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.HeatEquation

/-!
# Sharp ordinary heat-flow curvature of a strongly convex C¹,¹ prior

The previously checked sharp smooth-prior estimate transfers through
convolution mollifiers and normalization. The result concerns the actual
positive-time heat density, at every positive variance; neither a
unit-radius restriction nor a pre-assumed smooth prior is used.
-/

namespace ColdStartV13.HeatReferenceCurvature
open MeasureTheory ProbabilityTheory
open CurvatureBridge GibbsCurvature GaussianConvolution HeatEquation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Negative log density of convolved Gibbs stays sharply curved, even
when the input Hessian exists only almost everywhere. Integrability of the
original Gibbs weight is explicit. The sole smooth-prior core theorem
used here has already been proved with the normalized Gibbs law. -/
theorem heat_hessian_bounds {U : E → ℝ} {m L t : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (ht : 0 < t)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    let P := fun y => -Real.log (density (gibbs U) t y)
    ContDiff ℝ 2 P ∧ HessianBounds P (m/(1+m*t)) (L/(1+L*t)) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hrt : r^2 = t := Real.sq_sqrt ht.le
  let C := gaussPrefactor E t
  have hC : 0 < C := gaussPrefactor_pos ht
  let Q := gaussPotential volume C t U
  let P := fun y => -Real.log (density (gibbs U) t y)
  let c := Real.log (partition U) + Real.log C - Real.log (gaussPrefactor E t)
  have hshift : P = fun y => Q y + c := by
    have hc := smoothedPotential_normalized_eq hd.continuous hi (a := 1) one_pos hr hC
    have hs : scaledPotential U 1 = U := by
      funext x
      simp only [scaledPotential, Real.sqrt_one, one_smul]
    have he : P = smoothedPotential (gibbs U) r := by
      funext y
      simp only [P, density, HeatEquation.prefactor, normalizer, weight, smoothedPotential, hrt,
        norm_sub_rev y]
    rw [he]
    simpa only [hs, Real.sqrt_one, one_mul, one_smul, hrt, Q, c] using hc
  have hpc : ContDiff ℝ 2 P := by
    have he : P = smoothedPotential (gibbs U) r := by
      funext y
      simp only [P, density, HeatEquation.prefactor, normalizer, weight, smoothedPotential, hrt,
        norm_sub_rev y]
    rw [he]
    exact smoothedPotential_contDiff (gibbs U) hr
  have hQ : Q = fun y => P y-c := by
    funext y
    rw [hshift]
    exact (add_sub_cancel_right (Q y) c).symm
  have hQc : ContDiff ℝ 2 Q := by rw [hQ]; exact hpc.sub contDiff_const
  have hb := (bounds_of_strongConvex_lipschitz hsc hd hLip).gaussian volume hd.continuous
    hm.le (hm.le.trans hmL) hi hC ht fun V hV hVb =>
      SmoothGibbsCurvature.gaussPotential_bounds hV hm hmL hVb hC ht
  have hH := (bounds_iff_hessian (hQc.differentiable (by norm_num))
    (hQc.fderiv_right (m := 1) (by norm_num)).differentiable_one).1 hb
  have hdf : fderiv ℝ P = fderiv ℝ Q := by
    rw [hshift]
    exact funext fun _ => fderiv_add_const _
  change ContDiff ℝ 2 P ∧ HessianBounds P (m/(1+m*t)) (L/(1+L*t))
  exact ⟨hpc, by simpa only [HessianBounds, hdf] using hH⟩

/-- For a v13-style known minimizer, strong convexity itself supplies the
normalizer. This is directly usable for the heat-flow coefficient in
relative Fisher evolution. -/
theorem heat_hessian_bounds_of_mode {U : E → ℝ} {m L t : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (ht : 0 < t)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) :
    let P := fun y => -Real.log (density (gibbs U) t y)
    ContDiff ℝ 2 P ∧ HessianBounds P (m/(1+m*t)) (L/(1+L*t)) :=
  heat_hessian_bounds hm hmL ht hsc hd hLip
    (gibbs_integrable_of_mode hm hsc hd.continuous x₀ hmode)

end
end ColdStartV13.HeatReferenceCurvature
