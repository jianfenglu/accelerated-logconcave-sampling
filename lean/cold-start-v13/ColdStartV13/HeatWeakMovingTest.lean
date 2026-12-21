import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatReferenceContinuity
import ColdStartV13.HeatEndpoint

/-! The genuine heat law solves the continuity equation in weak form
against moving compact C¹ tests; the derivative is justified by a wider
Gaussian density envelope at every positive time. -/
namespace ColdStartV13.HeatWeakMovingTest
open Set Filter Topology MeasureTheory InnerProductSpace
open scoped Laplacian
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature ColdStartV13.HeatFlowVelocity
open ColdStartV13.HeatReferenceContinuity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_iterated {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v x : E) :
    directional (directional g v) v x =
    iteratedFDeriv ℝ 2 g x ![v,v] := by
  have hD := (hg.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hD.hasFDerivAt
  change HasFDerivAt (directional g v) _ x at he
  rw [iteratedFDeriv_two_apply]
  exact congrFun (congrArg DFunLike.coe he.fderiv) v

/-- One spatial derivative on the test; no C² bound on the test is
needed. The heat density itself is smooth and need not have compact support. -/
theorem compact_heat_laplacian_ibp {f g : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f) :
    Integrable (fun x => f x * (Δ g) x) volume ∧
    Integrable (fun x => fderiv ℝ f x (gradient g x)) volume ∧
    (∫ x, f x * (Δ g) x) = -(∫ x, fderiv ℝ f x (gradient g x)) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have he (x : E) : (Δ g) x = ∑ i, directional (directional g (b i)) (b i) x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp only [directional_iterated hg]
  have H := DirectionDomain.of_hasCompactSupport volume hf hg hfc
  have hp (x : E) :
      fderiv ℝ f x (gradient g x) = ∑ i, directional f (b i) x * directional g (b i) x := by
    rw [← toDual_gradient (f:=f) (x:=x)]
    change inner ℝ (gradient f x) (gradient g x) = _
    simp only [directional, ← toDual_gradient (f:=f) (x:=x),
      ← toDual_gradient (f:=g) (x:=x), toDual_apply_apply]
    simpa only [real_inner_comm (gradient g x)] using
      (b.sum_inner_mul_inner (gradient f x) (gradient g x)).symm
  simp_rw [he,hp,Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (H (b i)).derivative_density),
    integrable_finsetSum _ (fun i _ => (H (b i)).derivative_test),?_⟩
  rw [integral_finsetSum _ (fun i _ => (H (b i)).derivative_density),
    integral_finsetSum _ (fun i _ => (H (b i)).derivative_test),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hD := (hg.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (H (b i)).derivative_test
    (H (b i)).derivative_density (H (b i)).boundary (fun x _ => hf.differentiable_one x)
    (fun x _ => (ContinuousLinearMap.apply ℝ ℝ (b i)).differentiable.comp hD x)

theorem integral_heatLaw_eq (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 < t) (f : E → ℝ) :
    (∫ x, f x ∂heatLaw p t) = ∫ x, density p t x*f x := by
  obtain ⟨hc,hp⟩ := gaussian_density_contDiff_pos p ht
  rw [heatLaw_eq_densityLaw p ht,densityLaw,integral_withDensity_eq_integral_toReal_smul
    (hc.continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (hp x).le,smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem slice_time (Φ : ℝ×E → ℝ) (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (x : E) :
    HasDerivAt (fun u => Φ (u,x)) (fderiv ℝ Φ (t,x) ((1:ℝ),0)) t :=
  (hΦ.differentiable_one (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Actual weak equation at positive time, with both time and space
parts of the moving test included. -/
theorem heatLaw_weak_moving_test {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (Φ : ℝ×E → ℝ) (hΦ : ContDiff ℝ 1 Φ) {B C : ℝ}
    (hB : ∀ p, ‖Φ p‖ ≤ B) (hC : ∀ p, ‖fderiv ℝ Φ p‖ ≤ C)
    {t : ℝ} (ht : 0 < t) (hcs : HasCompactSupport (fun x => Φ (t,x))) :
    HasDerivAt (fun u => ∫ x, Φ (u,x) ∂heatLaw (gibbs U) u)
      ((∫ x, fderiv ℝ Φ (t,x) ((1:ℝ),0) ∂heatLaw (gibbs U) t) +
        ∫ x, fderiv ℝ (fun y => Φ (t,y)) x (heatVelocity U t x)
          ∂heatLaw (gibbs U) t) t := by
  let p := gibbs U
  let : IsProbabilityMeasure p := gibbs_probability hi
  let ρ := density p
  let S := Icc (t/2) (2*t)
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hpos (u : ℝ) (hu : u ∈ S) : 0 < u := (show 0 < t/2 by positivity).trans_le hu.1
  have hcont (u : ℝ) (hu : 0 < u) : ContDiff ℝ 2 (ρ u) :=
    (gaussian_density_contDiff_pos p hu).1
  have hρ (u : ℝ) (hu : 0 < u) (x : E) : 0 < ρ u x :=
    (gaussian_density_contDiff_pos p hu).2 x
  obtain ⟨A,hA,hAd⟩ := time_window_bounds p (show 0 < t/2 by positivity)
    (show t/2 ≤ 2*t by linarith)
  let F := fun u x => ρ u x*Φ (u,x)
  let D := fun u x => ((Δ (ρ u)) x/2)*Φ (u,x)+ρ u x*fderiv ℝ Φ (u,x) ((1:ℝ),0)
  have h0 (u : ℝ) (hu : 0 < u) : Integrable (F u) volume := by
    apply ((density_integrable_volume p hu).const_mul B).mono'
      ((hcont u hu).continuous.mul (hΦ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    filter_upwards with x
    change ‖ρ u x*Φ (u,x)‖ ≤ B*ρ u x
    rw [norm_mul,Real.norm_of_nonneg (hρ u hu x).le]
    exact (mul_le_mul_of_nonneg_left (hB (u,x)) (hρ u hu x).le).trans_eq (mul_comm _ _)
  have hF : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) volume := by
    filter_upwards [hS] with u hu
    exact (h0 u (hpos u hu)).aestronglyMeasurable
  have hϕt (u : ℝ) : Continuous (fun x : E => fderiv ℝ Φ (u,x) ((1:ℝ),0)) :=
    (((hΦ.fderiv_right (m:=0) (by norm_num)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  have hLap (u : ℝ) (hu : 0 < u) : Continuous (Δ (ρ u)) := by
    rw [show (Δ (ρ u)) = fun x => ∑ i, iteratedFDeriv ℝ 2 (ρ u) x
        ![(stdOrthonormalBasis ℝ E) i,(stdOrthonormalBasis ℝ E) i] by
      ext x; rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]]
    exact continuous_finsetSum _ fun i _ => Continuous.eval
      ((hcont u hu).continuous_iteratedFDeriv (by norm_num)) continuous_const
  have hdC : Continuous (fun x => ((Δ (ρ t)) x/2)*Φ (t,x)) := ((hLap t ht).div_const 2).mul
    (hΦ.continuous.comp (continuous_const.prodMk continuous_id))
  have hD : AEStronglyMeasurable (D t) volume := (hdC.add ((hcont t ht).continuous.mul (hϕt t))).aestronglyMeasurable
  let bound := fun x => A*(B/2+C)*ρ (2*(2*t)) x
  have hdom : ∀ᵐ x ∂(volume : Measure E), ∀ u ∈ S, ‖D u x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    have hr := (hρ u (hpos u hu) x).le
    have hz : ‖fderiv ℝ Φ (u,x) ((1:ℝ),0)‖ ≤ C := by
      refine ((fderiv ℝ Φ (u,x)).le_opNorm ((1:ℝ),(0:E))).trans ?_
      simpa [Prod.norm_def] using hC (u,x)
    have hW : 0 ≤ ρ (2*(2*t)) x := (hρ _ (by positivity) x).le
    have hLapBound := (hAd u hu x).2.2.1
    have hρBound := (hAd u hu x).1
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Real.norm_of_nonneg hr,Real.norm_eq_abs,abs_div,
      abs_of_pos (show 0 < (2:ℝ) by norm_num)]
    have hφ : |Φ (u,x)| ≤ B := hB _
    have hψ : |fderiv ℝ Φ (u,x) ((1:ℝ),0)| ≤ C := hz
    have h1 := mul_le_mul (div_le_div_of_nonneg_right hLapBound (by norm_num : (0:ℝ) ≤ 2))
      hφ (abs_nonneg _) (div_nonneg (mul_nonneg hA.le hW) (by norm_num : (0:ℝ) ≤ 2))
    have h2 := mul_le_mul hρBound hψ (abs_nonneg _) (mul_nonneg hA.le hW)
    calc
      _ ≤ A*ρ (2*(2*t)) x/2*B+(A*ρ (2*(2*t)) x)*C := add_le_add h1 h2
      _ = bound x := by dsimp [bound]; ring
  have hbd : Integrable bound volume := (density_integrable_volume p (by positivity : 0 < 2*(2*t))).const_mul _
  have hDiff : ∀ᵐ x ∂(volume : Measure E), ∀ u ∈ S,
      HasDerivAt (F · x) (D u x) u := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    convert (gaussian_density_heat_PDE p (hpos u hu) x).mul (slice_time Φ hΦ u x) using 1
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hF (h0 t ht)
    hD hdom hbd hDiff
  let φ := fun x : E => Φ (t,x)
  have hφ : ContDiff ℝ 1 φ := hΦ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ha,hg,he⟩ := compact_heat_laplacian_ibp hφ (hcont t ht) hcs
  have hAint : Integrable (fun x => ((Δ (ρ t)) x/2)*φ x) volume := by
    convert ha.div_const 2 using 1
    ext x; ring
  have hBint : Integrable (fun x => ρ t x*fderiv ℝ Φ (t,x) ((1:ℝ),0)) volume := by
    refine ((density_integrable_volume p ht).const_mul C).mono'
      ((hcont t ht).continuous.mul (hϕt t)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hρ t ht x).le]
    have hh := (fderiv ℝ Φ (t,x)).le_opNorm ((1:ℝ),(0:E))
    simp only [Prod.norm_def, norm_one,norm_zero,max_eq_left zero_le_one,mul_one] at hh
    exact (mul_le_mul_of_nonneg_left (hh.trans (hC _)) (hρ t ht x).le).trans_eq (mul_comm _ _)
  have hflux (x : E) :
      ρ t x*fderiv ℝ φ x (heatVelocity U t x) = -(fderiv ℝ φ x (gradient (ρ t) x))/2 := by
    calc
      _ = fderiv ℝ φ x (ρ t x • heatVelocity U t x) := by rw [map_smul,smul_eq_mul]
      _ = _ := by rw [actual_heat_flux_eq hi ht x,map_smul,smul_eq_mul]; ring
  have hdval : (∫ x, D t x) =
      ((∫ x, fderiv ℝ Φ (t,x) ((1:ℝ),0) ∂heatLaw p t) +
        ∫ x, fderiv ℝ φ x (heatVelocity U t x) ∂heatLaw p t) := by
    rw [integral_heatLaw_eq p ht, integral_heatLaw_eq p ht]
    change (∫ x, ((Δ (ρ t)) x/2)*φ x+ρ t x*fderiv ℝ Φ (t,x) ((1:ℝ),0)) =
      (∫ x, ρ t x*fderiv ℝ Φ (t,x) ((1:ℝ),0)) +
      ∫ x, ρ t x*fderiv ℝ φ x (heatVelocity U t x)
    simp_rw [hflux]
    rw [integral_add hAint hBint]
    have hEq : (∫ x, ((Δ (ρ t)) x/2)*φ x) =
        (∫ x, -(fderiv ℝ φ x (gradient (ρ t) x))/2) := by
      calc
        _ = (∫ x, φ x * (Δ (ρ t)) x)/2 := by rw [← integral_div]; congr 1; ext x; ring
        _ = -(∫ x, fderiv ℝ φ x (gradient (ρ t) x))/2 := by rw [he]
        _ = _ := by rw [integral_div,integral_neg]
    rw [hEq,add_comm]
  rw [hdval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact integral_heatLaw_eq p hu (fun x => Φ (u,x))

end
end ColdStartV13.HeatWeakMovingTest

#assert_standard_axioms ColdStartV13.HeatWeakMovingTest.heatLaw_weak_moving_test
#print axioms ColdStartV13.HeatWeakMovingTest.heatLaw_weak_moving_test
