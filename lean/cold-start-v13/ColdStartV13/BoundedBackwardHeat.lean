import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatWeakMovingTest
import Mathlib.MeasureTheory.Integral.Prod

/-! The heat semigroup on an arbitrary bounded continuous real test,
including tests not integrable against Haar measure and time zero. -/
namespace ColdStartV13.BoundedBackwardHeat
open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatWeakMovingTest ColdStartV13.HeatTail
open scoped Laplacian NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The true variance-parametrized Gaussian semigroup on bounded tests. -/
def applyHeat (f : E →ᵇ ℝ) (t : ℝ) (y : E) : ℝ :=
  ∫ z, f (y+Real.sqrt t • z) ∂stdGaussian E

omit [BorelSpace E] in
@[simp] theorem applyHeat_zero (f : E →ᵇ ℝ) (y : E) : applyHeat f 0 y = f y := by
  simp [applyHeat]

private theorem applyHeat_integrand (f : E →ᵇ ℝ) (t : ℝ) (y : E) :
    Integrable (fun z => f (y+Real.sqrt t • z)) (stdGaussian E) :=
  Integrable.of_bound (f.continuous.comp (by fun_prop : Continuous (fun z => y+Real.sqrt t • z))).aestronglyMeasurable
    ‖f‖ (Filter.Eventually.of_forall fun z => f.norm_coe_le_norm _)

theorem norm_applyHeat_le (f : E →ᵇ ℝ) (t : ℝ) (y : E) : ‖applyHeat f t y‖ ≤ ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono (applyHeat_integrand f t y).norm
    (integrable_const ‖f‖) fun z => f.norm_coe_le_norm (y+Real.sqrt t • z)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem applyHeat_preserves_lipschitz (f : E →ᵇ ℝ) {K : ℝ≥0} (hK : LipschitzWith K f)
    (t : ℝ) : LipschitzWith K (applyHeat f t) := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [dist_eq_norm]
  have hΔ := (applyHeat_integrand f t y).sub (applyHeat_integrand f t y')
  have H (z : E) : ‖f (y+Real.sqrt t • z)-f (y'+Real.sqrt t • z)‖ ≤ K*dist y y' := by
    have h := hK.dist_le_mul (y+Real.sqrt t • z) (y'+Real.sqrt t • z)
    simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using h
  unfold applyHeat
  rw [← integral_sub (applyHeat_integrand f t y) (applyHeat_integrand f t y')]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono hΔ.norm (integrable_const (K*dist y y')) H
  simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using h

/-- Joint continuity through variance zero, with no smoothness or decay
requirement on the bounded continuous test. -/
theorem applyHeat_joint_continuous (f : E →ᵇ ℝ) :
    Continuous (Function.uncurry (applyHeat f)) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Filter.Eventually.of_forall fun q => (applyHeat_integrand f q.1 q.2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const ‖f‖) (Filter.Eventually.of_forall fun z => ?_)
  exact (show Continuous (fun q : ℝ×E => f (q.2+Real.sqrt q.1 • z)) from
    f.continuous.comp (by fun_prop)).continuousAt

/-- Exact Gaussian density integral for `applyHeat`. -/
theorem applyHeat_eq_density (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (y : E) :
    applyHeat f t y = ∫ x, density (Measure.dirac y) t x*f x := by
  rw [← integral_heatLaw_eq (Measure.dirac y) ht]
  unfold heatLaw
  rw [integral_map (by fun_prop : Measurable (fun p : E×E => p.1+Real.sqrt t • p.2)).aemeasurable
    f.continuous.aestronglyMeasurable]
  have h : Integrable (fun p : E×E => f (p.1+Real.sqrt t • p.2))
      ((Measure.dirac y).prod (stdGaussian E)) :=
    Integrable.of_bound (f.continuous.comp (by fun_prop)).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm _)
  rw [integral_prod _ h,integral_dirac]
  rfl

theorem density_dirac_heat (t : ℝ) (x y : E) :
    density (Measure.dirac x) t y = prefactor E t*weight t y x := by
  simp [density,normalizer]

private theorem timeLaplace_continuous (y : E) {t : ℝ} (ht : 0 < t) :
    Continuous (Δ (density (Measure.dirac y) t)) := by
  let b := stdOrthonormalBasis ℝ E
  rw [show (Δ (density (Measure.dirac y) t)) = fun x =>
      ∑ i, iteratedFDeriv ℝ 2 (density (Measure.dirac y) t) x ![b i,b i] by
    ext x; rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]]
  exact continuous_finsetSum _ fun _ _ => Continuous.eval
    ((gaussian_density_contDiff_pos (Measure.dirac y) ht).1.continuous_iteratedFDeriv (by norm_num))
    continuous_const

set_option maxHeartbeats 350000 in
/-- Actual derivative in variance for the Gaussian semigroup on bounded
tests. The widened heat kernel dominates derivatives on both sides of
every positive variance, so no integrability of the test itself against
Lebesgue measure is needed. -/
theorem applyHeat_time_hasDerivAt (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (y : E) :
    HasDerivAt (fun s => applyHeat f s y)
      (∫ x, ((Δ (density (Measure.dirac y) t)) x/2)*f x) t := by
  let p := Measure.dirac y
  let S := Icc (t/2) (2*t)
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hpos (u : ℝ) (hu : u ∈ S) : 0 < u := (show 0 < t/2 by positivity).trans_le hu.1
  let F := fun s x => density p s x*f x
  let D := fun s x => ((Δ (density p s)) x/2)*f x
  have hI (s : ℝ) (hs : 0 < s) : Integrable (F s) volume := by
    obtain ⟨hc,hp⟩ := gaussian_density_contDiff_pos p hs
    refine ((density_integrable_volume p hs).const_mul ‖f‖).mono'
      (hc.continuous.mul f.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    change ‖density p s x*f x‖ ≤ ‖f‖*density p s x
    rw [norm_mul,Real.norm_of_nonneg (hp x).le]
    exact (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (hp x).le).trans_eq (mul_comm _ _)
  obtain ⟨b,hb,hbound⟩ := gaussian_heat_tangent_has_integrable_envelope p
    (show 0 < t/2 by positivity) (show t/2 ≤ 2*t by linarith)
  have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Filter.mem_of_superset hS fun s hs => (hI s (hpos s hs)).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (D t) volume :=
    (((timeLaplace_continuous y ht).div_const 2).mul f.continuous).aestronglyMeasurable
  have hD : ∀ᵐ x ∂(volume : Measure E), ∀ s ∈ S, HasDerivAt (F · x) (D s x) s :=
    Filter.Eventually.of_forall fun x s hs => (gaussian_density_heat_PDE p (hpos s hs) x).mul_const (f x)
  have hBnd : ∀ᵐ x ∂(volume : Measure E), ∀ s ∈ S, ‖D s x‖ ≤ ‖f‖ * b x := by
    refine Filter.Eventually.of_forall fun x s hs => ?_
    have hb0 := (norm_nonneg _).trans (hbound s hs x)
    change ‖((Δ (density p s)) x/2)*f x‖ ≤ _
    rw [norm_mul,mul_comm ‖f‖]
    exact mul_le_mul (hbound s hs x) (f.norm_coe_le_norm x) (norm_nonneg _) hb0
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hFm (hI t ht)
    hDm hBnd (hb.const_mul ‖f‖) hD
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact applyHeat_eq_density f hs y

end
end ColdStartV13.BoundedBackwardHeat

#assert_standard_axioms ColdStartV13.BoundedBackwardHeat.applyHeat_joint_continuous
#print axioms ColdStartV13.BoundedBackwardHeat.applyHeat_joint_continuous
#assert_standard_axioms ColdStartV13.BoundedBackwardHeat.applyHeat_time_hasDerivAt
#print axioms ColdStartV13.BoundedBackwardHeat.applyHeat_time_hasDerivAt
