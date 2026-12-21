import ColdStartV13.ObservationLaw
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Heat PDE for the actual Gaussian observation density

The time parameter is the variance, not the standard deviation. No input
moments are required at a strictly positive variance: the differentiated
Gaussian weight is uniformly bounded on a time neighborhood. Spatial
derivatives use the checked posterior mean and covariance identities.
The time and spatial derivative sides are both related to the same
unscaled second-moment integral of the Gaussian kernel.

This theorem does not assert domination of the *relative entropy*
integrand at positive times or continuity at time zero.
-/

namespace ColdStartV13.HeatEquation

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def weight (v : ℝ) (y x : E) : ℝ := Real.exp (-‖x-y‖^2/(2*v))

def prefactor (E : Type*) [AddCommGroup E] [Module ℝ E] (v : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi*v))⁻¹)^Module.finrank ℝ E

def normalizer (p : Measure E) (v : ℝ) (y : E) : ℝ := ∫ x, weight v y x ∂p

def secondIntegral (p : Measure E) (v : ℝ) (y : E) : ℝ :=
  ∫ x, weight v y x * ‖x-y‖^2 ∂p

def density (p : Measure E) (v : ℝ) (y : E) : ℝ := prefactor E v * normalizer p v y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_le_one {v : ℝ} (hv : 0 < v) (y x : E) : weight v y x ≤ 1 := by
  unfold weight
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_mul_norm_sq_le {v : ℝ} (hv : 0 < v) (y x : E) :
    weight v y x * ‖x-y‖^2 ≤ 2*v := by
  let q := ‖x-y‖^2/(2*v)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have h₁ : q ≤ Real.exp q := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp q)
  have h₂ : Real.exp (-q)*q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-q)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*v by positivity)
  have hh : q*(2*v) = ‖x-y‖^2 := by dsimp only [q]; field_simp [hv.ne']
  rw [mul_assoc, hh, one_mul] at h₃
  simpa only [q, weight, neg_div] using h₃

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_weight (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) : Integrable (weight v y) p := by
  have hc : Continuous (weight v y) := by unfold weight; fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ weight v y x from (Real.exp_pos _).le)]
  exact weight_le_one hv y x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem normalizer_pos (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) : 0 < normalizer p v y :=
  integral_exp_pos (integrable_weight p hv y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_weight_second (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) : Integrable (fun x => weight v y x * ‖x-y‖^2) p := by
  have hc : Continuous (fun x => weight v y x * ‖x-y‖^2) := by unfold weight; fun_prop
  refine (integrable_const (2*v)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by unfold weight; positivity)]
  exact weight_mul_norm_sq_le hv y x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_time_hasDerivAt {v : ℝ} (hv : 0 < v) (y x : E) :
    HasDerivAt (fun u => weight u y x) (weight v y x * ‖x-y‖^2/(2*v^2)) v := by
  have hd := (hasDerivAt_const v (-‖x-y‖^2)).fun_div
    ((hasDerivAt_id' v).const_mul 2) (show 2*v ≠ 0 by positivity)
  have hh := hd.exp
  convert hh using 1
  · rfl
  · simp only [weight]
    field_simp [hv.ne']
    ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem normalizer_time_hasDerivAt (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) :
    HasDerivAt (fun u => normalizer p u y) (secondIntegral p v y/(2*v^2)) v := by
  let s : Set ℝ := Set.Ioi (v/2)
  let A : ℝ → E → ℝ := fun u x => weight u y x * ‖x-y‖^2/(2*u^2)
  have hvs : v ∈ s := by change v/2 < v; linarith
  have hs : s ∈ 𝓝 v := Ioi_mem_nhds hvs
  have hc (u : ℝ) : Continuous (weight u y) := by unfold weight; fun_prop
  have hA : Continuous (A v) := by unfold A weight; fun_prop
  have hm : ∀ᶠ u in 𝓝 v, AEStronglyMeasurable (weight u y) p :=
    Filter.Eventually.of_forall fun u => (hc u).aestronglyMeasurable
  have hdom : ∀ᵐ x ∂p, ∀ u ∈ s, ‖A u x‖ ≤ 2/v := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    have hu' : v/2 < u := hu
    have hup : 0 < u := by linarith
    rw [Real.norm_of_nonneg (by unfold A weight; positivity)]
    calc A u x ≤ 2*u/(2*u^2) :=
          div_le_div_of_nonneg_right (weight_mul_norm_sq_le hup y x) (by positivity)
      _ = 1/u := by field_simp [hup.ne']
      _ ≤ 2/v := by
        apply (le_div_iff₀ hv).2
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hup).2
        linarith
  have hdiff : ∀ᵐ x ∂p, ∀ u ∈ s, HasDerivAt (fun u => weight u y x) (A u x) u :=
    Filter.Eventually.of_forall fun x u hu =>
      weight_time_hasDerivAt (lt_trans (by positivity) (show v/2 < u from hu)) y x
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm
    (integrable_weight p hv y) hA.aestronglyMeasurable hdom (integrable_const (2/v)) hdiff).2
  change HasDerivAt (fun u => normalizer p u y)
    (∫ x, (weight v y x * ‖x-y‖^2)/(2*v^2) ∂p) v at h
  rwa [integral_div] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_pos {v : ℝ} (hv : 0 < v) : 0 < prefactor E v := by
  unfold prefactor
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_log {v : ℝ} (hv : 0 < v) :
    prefactor E v = Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * Real.log (2*Real.pi*v)) := by
  rw [← Real.exp_log (prefactor_pos (E:=E) hv)]
  congr 1
  unfold prefactor
  rw [Real.log_pow, Real.log_inv, Real.log_sqrt (by positivity)]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_time_hasDerivAt {v : ℝ} (hv : 0 < v) :
    HasDerivAt (prefactor E) (-(Module.finrank ℝ E : ℝ)/(2*v) * prefactor E v) v := by
  have hd := (((hasDerivAt_id' v).const_mul (2*Real.pi)).log
    (show 2*Real.pi*v ≠ 0 by positivity)).const_mul (-(Module.finrank ℝ E : ℝ)/2)
  have hh := hd.exp
  have he : (fun u => Real.exp (-(Module.finrank ℝ E : ℝ)/2 * Real.log (2*Real.pi*u))) =ᶠ[𝓝 v]
      prefactor E :=
    Filter.mem_of_superset (Ioi_mem_nhds hv) (fun u hu => (prefactor_log (E:=E) (show 0 < u from hu)).symm)
  have hh' : HasDerivAt (fun u => Real.exp (-(Module.finrank ℝ E : ℝ)/2 * Real.log (2*Real.pi*u)))
      (-(Module.finrank ℝ E : ℝ)/(2*v) * prefactor E v) v := by
    convert hh using 1
    rw [prefactor_log (E:=E) hv]
    field_simp [hv.ne', Real.pi_ne_zero]
  exact hh'.congr_of_eventuallyEq he.symm

omit [FiniteDimensional ℝ E] in
theorem density_time_hasDerivAt (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) :
    HasDerivAt (fun u => density p u y)
      ((prefactor E v * secondIntegral p v y/v^2 -
        (Module.finrank ℝ E : ℝ)/v*density p v y)/2) v := by
  convert (prefactor_time_hasDerivAt (E:=E) hv).mul (normalizer_time_hasDerivAt p hv y) using 1
  · rfl
  · unfold density
    field_simp [hv.ne']
    ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem density_eq_marginalDensity (p : Measure E) {v : ℝ} (hv : 0 < v) (y : E) :
    ENNReal.ofReal (density p v y) =
      GaussianPosterior.marginalDensity p (Real.sqrt v) y := by
  unfold density normalizer weight prefactor GaussianPosterior.marginalDensity
    GaussianPosterior.prefactor GaussianPosterior.normalizer GaussianPosterior.weight
  rw [Real.sq_sqrt hv.le]

def potential (p : Measure E) (v : ℝ) (y : E) : ℝ := -Real.log (density p v y)

def posterior (p : Measure E) (v : ℝ) (y : E) : Measure E :=
  p.tilted (fun x => -‖x-y‖^2/(2*v))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem potential_eq_donor (p : Measure E) (v : ℝ) :
    potential p v = fun y => -Real.log (prefactor E v *
      ∫ x, Real.exp (-‖y-x‖^2/(2*v)) ∂p) := by
  funext y
  unfold potential density normalizer weight
  simp_rw [norm_sub_rev y]

private theorem potential_contDiff (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) : ContDiff ℝ 2 (potential p v) := by
  rw [potential_eq_donor]
  exact gaussian_convolution_integral_potential_c2 p hv (prefactor_pos (E:=E) hv)

omit [FiniteDimensional ℝ E] in
private theorem density_eq_exp_potential (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) : density p v = fun y => Real.exp (-potential p v y) := by
  funext y
  have hp : 0 < density p v y := mul_pos (prefactor_pos hv) (normalizer_pos p hv y)
  simp only [potential, neg_neg, Real.exp_log hp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv2_exp_neg (U : E → ℝ) (hU : ContDiff ℝ 2 U) (y z : E) :
    fderiv ℝ (fderiv ℝ (fun x => Real.exp (-U x))) y z z =
      Real.exp (-U y)*((fderiv ℝ U y z)^2-fderiv ℝ (fderiv ℝ U) y z z) := by
  let F := fun x => Real.exp (-U x)
  have hd (x : E) : HasFDerivAt F ((-F x) • fderiv ℝ U x) x := by
    simpa only [F, Pi.neg_apply, smul_neg, neg_smul] using
      (((hU.differentiable (by norm_num) x).hasFDerivAt).neg.exp)
  have hf : fderiv ℝ F = fun x => (-F x) • fderiv ℝ U x := funext fun x => (hd x).fderiv
  have hu := (hU.fderiv_right (m:=1) (by norm_num)).differentiable_one y
  have h := ((hd y).neg.smul hu.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => -F x • fderiv ℝ U x) y = _ at h
  change fderiv ℝ (fderiv ℝ F) y z z = _
  rw [hf, h]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, neg_apply,
    smul_eq_mul, Pi.neg_apply, F]
  ring

private theorem covariance_shift_second {P : Measure E} [IsProbabilityMeasure P]
    (hP : MemLp (fun x : E => x) 2 P) (y e : E) :
    (inner ℝ (y-(∫ x, x ∂P)) e)^2 + covarianceBilin P e e =
      ∫ x, (inner ℝ e (x-y))^2 ∂P := by
  let f := fun x => inner ℝ e (x-y)
  have hfp : MemLp f 2 P := (hP.sub (memLp_const y)).const_inner e
  have hXi : MemLp (fun x => inner ℝ e x) 2 P := hP.const_inner e
  have hCov : covarianceBilin P e e = variance f P := by
    rw [covarianceBilin_self hP e]
    unfold f
    simp_rw [inner_sub_right]
    exact (variance_sub_const hXi.aestronglyMeasurable _).symm
  have hmean : (∫ x, f x ∂P) = inner ℝ e ((∫ x, x ∂P)-y) := by
    have funInt : Integrable (fun x => x-y) P :=
      (hP.integrable (by norm_num)).sub (integrable_const y)
    have h := integral_inner (𝕜:=ℝ) funInt e
    change (∫ x, f x ∂P) = inner ℝ e (∫ x, x-y ∂P) at h
    rw [h, integral_sub (hP.integrable (by norm_num)) (integrable_const y),
      integral_const, probReal_univ, one_smul]
  rw [hCov, variance_eq_sub hfp]
  change (inner ℝ (y-(∫ x, x ∂P)) e)^2 + ((∫ x, (f x)^2 ∂P) - (∫ x, f x ∂P)^2) = _
  rw [hmean, real_inner_comm e (y-(∫ x, x ∂P)), inner_sub_right, inner_sub_right]
  dsimp only [f]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem posterior_second_integral (p : Measure E) (v : ℝ) (y : E) :
    (∫ x, ‖x-y‖^2 ∂(posterior p v y)) = secondIntegral p v y / normalizer p v y := by
  rw [posterior, secondIntegral, integral_tilted, ← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change (weight v y x / normalizer p v y)*‖x-y‖^2 =
    weight v y x*‖x-y‖^2/normalizer p v y
  ring

/-- Direct formula for the spatial Laplacian of the actual Gaussian
observation density using checked log-density derivatives. -/
theorem laplacian_density (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) :
    (Δ (density p v)) y = prefactor E v * secondIntegral p v y/v^2 -
      (Module.finrank ℝ E : ℝ)/v * density p v y := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let U := potential p v
  let P := posterior p v y
  let m := ∫ x, x ∂P
  let C := prefactor E v
  have hZ : 0 < normalizer p v y := normalizer_pos p hv y
  have hC : 0 < C := prefactor_pos hv
  have hU : ContDiff ℝ 2 U := potential_contDiff p hv
  have hD := gaussian_convolution_derivatives p hv hC
  have hP : IsProbabilityMeasure P := (hD.1 y).1
  have hP2 : MemLp (fun x : E => x) 2 P := (hD.1 y).2
  have hD1 (z : E) : fderiv ℝ U y z = inner ℝ (y-m) z/v := by
    rw [show U = potential p v from rfl, potential_eq_donor]
    exact hD.2.1 y z
  have hD2 (z : E) : fderiv ℝ (fderiv ℝ U) y z z =
      inner ℝ z z/v - covarianceBilin P z z/v^2 := by
    rw [show U = potential p v from rfl, potential_eq_donor]
    exact hD.2.2 y z z
  let moment := fun i : Fin (Module.finrank ℝ E) =>
    ∫ x, (inner ℝ (b i) (x-y))^2 ∂P
  have hMoment (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => (inner ℝ (b i) (x-y))^2) P :=
    ((hP2.sub (memLp_const y)).const_inner (b i)).integrable_sq
  have hMomentSum : (∑ i, moment i) = ∫ x, ‖x-y‖^2 ∂P := by
    dsimp only [moment]
    rw [← integral_finsetSum _ (fun i _ => hMoment i)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => b.sum_sq_inner_right (x-y))
  have hei (i : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fderiv ℝ (density p v)) y (b i) (b i) =
        density p v y * (moment i/v^2-1/v) := by
    rw [density_eq_exp_potential p hv]
    change fderiv ℝ (fderiv ℝ (fun x => Real.exp (-U x))) y (b i) (b i) =
      Real.exp (-U y) * (moment i/v^2-1/v)
    rw [fderiv2_exp_neg U hU, hD1, hD2, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one,
      one_pow, div_pow]
    have h := covariance_shift_second hP2 y (b i)
    change (inner ℝ (y-m) (b i))^2 + covarianceBilin P (b i) (b i) = moment i at h
    rw [← h]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (density p v) b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hei]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, hMomentSum]
  change density p v y * ((∫ x, ‖x-y‖^2 ∂(posterior p v y))/v^2 -
    ∑ _ : Fin (Module.finrank ℝ E), (1/v)) = _
  rw [posterior_second_integral p v y]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  unfold density
  field_simp [hv.ne', hZ.ne']

/-- Exact heat equation for the density of `X+sqrt(v)Z`, for all
positive variances and all probability priors. -/
theorem gaussian_density_heat_PDE (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) :
    HasDerivAt (fun u => density p u y) ((Δ (density p v)) y/2) v := by
  rw [laplacian_density p hv y]
  exact density_time_hasDerivAt p hv y

/-- The density solving the PDE is the density of the actual Gaussian
observation marginal, not a surrogate normalizer. -/
theorem gaussian_observation_density (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) :
    (p.prod (stdGaussian E)).map (fun x => x.1 + Real.sqrt v • x.2) =
      (volume : Measure E).withDensity (fun y => ENNReal.ofReal (density p v y)) := by
  rw [GaussianPosterior.observationMarginal_density p (Real.sqrt_pos.mpr hv)]
  congr 1
  funext y
  exact (density_eq_marginalDensity p hv y).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (y x : E) :
    weight u y x ≤ weight v y x := by
  unfold weight
  apply Real.exp_le_exp.mpr
  simp only [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left huv (by positivity)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem normalizer_mono (p : Measure E) [IsProbabilityMeasure p] {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (y : E) :
    normalizer p u y ≤ normalizer p v y :=
  integral_mono (integrable_weight p hu y) (integrable_weight p (lt_of_lt_of_le hu huv) y)
    (weight_mono hu huv y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    prefactor E v ≤ prefactor E u := by
  have hv := lt_of_lt_of_le hu huv
  unfold prefactor
  apply pow_le_pow_left₀ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left huv (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_second_le_doubled {v : ℝ} (hv : 0 < v) (y x : E) :
    weight v y x * ‖x-y‖^2 ≤ (4*v)*weight (2*v) y x := by
  have hw : weight v y x = weight (2*v) y x * weight (2*v) y x := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    field_simp [hv.ne']
    ring
  rw [hw, mul_assoc, mul_comm (4*v)]
  have h := weight_mul_norm_sq_le (show 0 < 2*v by positivity) y x
  have h' : (2:ℝ)*(2*v) = 4*v := by ring
  exact mul_le_mul_of_nonneg_left (h' ▸ h) (Real.exp_pos _).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem secondIntegral_le_wider (p : Measure E) [IsProbabilityMeasure p]
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (y : E) :
    secondIntegral p u y ≤ (4*u)*normalizer p (2*v) y := by
  have hv := lt_of_lt_of_le hu huv
  unfold secondIntegral normalizer
  rw [← integral_const_mul]
  refine integral_mono (integrable_weight_second p hu y)
    ((integrable_weight p (show 0 < 2*v by positivity) y).const_mul (4*u)) fun x => ?_
  exact (weight_second_le_doubled hu y x).trans
    (mul_le_mul_of_nonneg_left
      (weight_mono (show 0 < 2*u by positivity) (mul_le_mul_of_nonneg_left huv (by positivity)) y x)
      (by positivity))

/-- The normalized Gaussian observation density is a genuinely integrable
function of the observed position, for every positive variance. -/
theorem density_integrable_volume (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) : Integrable (density p v) (volume : Measure E) := by
  have hD : Continuous (density p v) := by
    rw [density_eq_exp_potential p hv]
    exact (potential_contDiff p hv).continuous.neg.rexp
  have hpos (y : E) : 0 ≤ density p v y :=
    mul_nonneg (prefactor_pos hv).le (normalizer_pos p hv y).le
  apply (lintegral_ofReal_ne_top_iff_integrable hD.aestronglyMeasurable
    (Filter.Eventually.of_forall hpos)).mp
  have he := withDensity_apply (μ := (volume : Measure E))
    (fun y => ENNReal.ofReal (density p v y)) MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  rw [← he, ← gaussian_observation_density p hv]
  exact measure_ne_top _ _

/-- A genuine integrable envelope for both the magnitude of the heat
derivative and the Laplacian divided by two on a compact positive-time
window. The right side is a constant times the density at the wider
variance `2*b`; it needs no input moments. This is a density bound, not
yet domination of the relative-entropy derivative (which includes ratios). -/
theorem gaussian_heat_tangent_dominated (p : Measure E) [IsProbabilityMeasure p]
    {a u b : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) (y : E) :
    ‖(Δ (density p u)) y/2‖ ≤
      ((4+(Module.finrank ℝ E : ℝ))/(2*a) * (prefactor E a/prefactor E (2*b))) *
        density p (2*b) y := by
  have hu := lt_of_lt_of_le ha hau
  have hb := lt_of_lt_of_le hu hub
  let d := (Module.finrank ℝ E : ℝ)
  let H := prefactor E a*normalizer p (2*b) y
  let A := prefactor E u*secondIntegral p u y/u^2
  let B := d/u*density p u y
  have hfA : 0 ≤ A := by
    unfold A secondIntegral
    refine div_nonneg (mul_nonneg (prefactor_pos hu).le ?_) (sq_nonneg _)
    exact integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hfB : 0 ≤ B :=
    mul_nonneg (div_nonneg (by positivity) hu.le)
      (mul_nonneg (prefactor_pos hu).le (normalizer_pos p hu y).le)
  have hfH : 0 ≤ H := mul_nonneg (prefactor_pos ha).le
    (normalizer_pos p (show 0 < 2*b by positivity) y).le
  have hs : prefactor E u*normalizer p (2*b) y ≤ H :=
    mul_le_mul_of_nonneg_right (prefactor_anti ha hau) (normalizer_pos p (show 0 < 2*b by positivity) y).le
  have hd : density p u y ≤ H :=
    (mul_le_mul_of_nonneg_left (normalizer_mono p hu
      (hub.trans (by linarith)) y) (prefactor_pos hu).le).trans hs
  have hA : A ≤ (4/a)*H := by
    calc
      A ≤ prefactor E u*((4*u)*normalizer p (2*b) y)/u^2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (secondIntegral_le_wider p hu hub y) (prefactor_pos hu).le)
          (sq_nonneg _)
      _ = (4/u)*(prefactor E u*normalizer p (2*b) y) := by field_simp [hu.ne']
      _ ≤ (4/a)*H := by
        exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha hau) hs
          (mul_nonneg (prefactor_pos hu).le (normalizer_pos p (show 0 < 2*b by positivity) y).le)
          (by positivity)
  have hB : B ≤ (d/a)*H :=
    mul_le_mul (div_le_div_of_nonneg_left (by positivity) ha hau) hd
      (mul_nonneg (prefactor_pos hu).le (normalizer_pos p hu y).le) (by positivity)
  have h := abs_sub A B
  rw [abs_of_nonneg hfA, abs_of_nonneg hfB] at h
  rw [laplacian_density p hu y]
  change ‖(A-B)/2‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
  calc |A - B|/2 ≤ ((4/a)*H+(d/a)*H)/2 :=
        div_le_div_of_nonneg_right (h.trans (add_le_add hA hB)) (by norm_num)
    _ = _ := by
      dsimp only [H, d, density]
      field_simp [ha.ne', (prefactor_pos (E:=E) (show 0 < 2*b by positivity)).ne']

theorem gaussian_density_contDiff_pos (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) : ContDiff ℝ 2 (density p v) ∧ ∀ y, 0 < density p v y := by
  constructor
  · rw [density_eq_exp_potential p hv]
    exact (potential_contDiff p hv).neg.exp
  · exact fun y => mul_pos (prefactor_pos hv) (normalizer_pos p hv y)

theorem gaussian_heat_tangent_has_integrable_envelope (p : Measure E)
    [IsProbabilityMeasure p] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ bound : E → ℝ, Integrable bound volume ∧
      ∀ u ∈ Set.Icc a b, ∀ y, ‖(Δ (density p u)) y/2‖ ≤ bound y := by
  have hb := lt_of_lt_of_le ha hab
  let c := ((4+(Module.finrank ℝ E : ℝ))/(2*a) * (prefactor E a/prefactor E (2*b)))
  exact ⟨fun y => c*density p (2*b) y,
    (density_integrable_volume p (show 0 < 2*b by positivity)).const_mul c,
    fun _ hu y => gaussian_heat_tangent_dominated p ha hu.1 hu.2 y⟩

end
end ColdStartV13.HeatEquation
