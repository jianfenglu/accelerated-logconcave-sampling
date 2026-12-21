import ColdStartV13.EulerMixtureDensity
import ColdStartV13.HeatPosteriorJointMoments
import ColdStartV13.PosteriorWeakIBP
import ColdStartV13.GibbsLowerCurvatureLogSobolev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# Genuine finite Fisher information for the Euler interpolation

The observation score is the mean Gaussian noise conditional on
the endpoint. Jensen and the checked joint posterior displacement
identity give the exact finite Fisher bound d/(2t).
-/

namespace ColdStartV13.EulerMixtureFisher

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.ApproxLMCTransfer ColdStartV13.ExactLMCMixing
open ColdStartV13.EulerMixtureDensity ColdStartV13.HeatPosteriorJointMoments
open ColdStartV13.GibbsCurvature
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem observation_score_sq_bound (p : Measure E) [IsProbabilityMeasure p] {τ : ℝ}
    (hτ : 0 < τ) (y : E) :
    ‖fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z)) y‖^2 ≤
      (∫ x, ‖x-y‖^2 ∂(GaussianConvolution.posterior p (Real.sqrt τ) y))/τ^2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R := GaussianConvolution.posterior p (Real.sqrt τ) y
  let C := HeatEquation.prefactor E τ
  have hC : 0 < C := by unfold C HeatEquation.prefactor; positivity
  have hR : R = p.tilted (fun x => -‖x-y‖^2/(2*τ)) := by
    unfold R GaussianConvolution.posterior
    rw [Real.sq_sqrt hτ.le]
  have h := Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives p hτ hC
  have ⟨hP,hP2⟩ := h.1 y
  change IsProbabilityMeasure (p.tilted (fun x => -‖x-y‖^2/(2*τ))) at hP
  change MemLp (fun x : E => x) 2 (p.tilted (fun x => -‖x-y‖^2/(2*τ))) at hP2
  rw [← hR] at hP hP2
  have hQ : ∀ v, fderiv ℝ (fun z => -Real.log (C*∫ x, Real.exp (-‖z-x‖^2/(2*τ)) ∂p)) y v =
      inner ℝ (y-∫ x, x ∂(p.tilted (fun x => -‖x-y‖^2/(2*τ)))) v/τ := h.2.1 y
  rw [← hR] at hQ
  have he : (fun z => -Real.log (C*∫ x, Real.exp (-‖z-x‖^2/(2*τ)) ∂p)) =
      -(fun z => Real.log (HeatEquation.density p τ z)) := by
    funext z
    unfold HeatEquation.density HeatEquation.normalizer HeatEquation.weight C
    simp only [norm_sub_rev z,Pi.neg_apply]
  rw [he,fderiv_neg] at hQ
  have hL : fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z)) y =
      -τ⁻¹ • innerSL ℝ (y-∫ x, x ∂R) := by
    ext v
    have hh := hQ v
    change -(fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z)) y v) =
      inner ℝ (y-∫ x, x ∂R) v/τ at hh
    rw [smul_apply,innerSL_apply_apply,smul_eq_mul]
    calc
      _ = -(inner ℝ (y-∫ x, x ∂R) v/τ) := neg_eq_iff_eq_neg.mp hh
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hXi : Integrable (fun x : E => x) R := hP2.integrable (by norm_num)
  have hD2 : MemLp (fun x : E => x-y) 2 R := hP2.sub (memLp_const y)
  have hDsq := (memLp_two_iff_integrable_sq_norm hD2.aestronglyMeasurable).mp hD2
  have hDn := (hD2.integrable (by norm_num)).norm
  have hDint : (∫ x, x-y ∂R) = (∫ x, x ∂R)-y := by
    rw [integral_sub hXi (integrable_const _)]
    simp
  have hJ := (Even.convexOn_pow (𝕜:=ℝ) (by decide : Even (2:ℕ))).map_integral_le
    ((continuous_id.pow 2).continuousOn) isClosed_univ
    (Filter.Eventually.of_forall fun _ => trivial) hDn hDsq
  have hJ' : ‖∫ x, x-y ∂R‖^2 ≤ ∫ x, ‖x-y‖^2 ∂R :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hJ
  rw [hL,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ τ⁻¹),
    innerSL_apply_norm,mul_pow,← norm_sub_rev, ← hDint, inv_pow]
  rw [div_eq_mul_inv,mul_comm _ (τ^2)⁻¹]
  exact mul_le_mul_of_nonneg_left hJ' (by positivity)

theorem observation_score_sq_integrable (p : Measure E) [IsProbabilityMeasure p] {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y => ‖fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z)) y‖^2)
      (HeatTail.heatLaw p τ) := by
  have h := gaussian_posterior_displacement_integrable p hτ
  have hC := HeatEquation.gaussian_density_contDiff_pos p hτ
  have hL : ContDiff ℝ 2 (fun z => Real.log (HeatEquation.density p τ z)) :=
    hC.1.log (fun y => (hC.2 y).ne')
  have hLc : Continuous (fderiv ℝ (fun z => Real.log (HeatEquation.density p τ z))) :=
    hL.continuous_fderiv (by norm_num)
  refine (h.div_const (τ^2)).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact observation_score_sq_bound p hτ y

theorem euler_score_sq_integrable (g : E → E) (hg : Measurable g) (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => ‖fderiv ℝ (fun z => Real.log (density g μ t z)) y‖^2)
      (interpolationLaw g t μ) := by
  let M := eulerMean g t
  have hM : Measurable M := by unfold M eulerMean; fun_prop
  have hμ : IsProbabilityMeasure (μ.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have h := observation_score_sq_integrable (μ.map M) (by positivity : 0 < 2*t)
  have he : HeatTail.heatLaw (μ.map M) (2*t) = interpolationLaw g t μ := by
    unfold HeatTail.heatLaw
    rw [HeatEquation.gaussian_observation_density (μ.map M) (by positivity),law_eq_withDensity g hg μ ht]
    congr 1
    funext y
    rw [density_eq_heat g hg]
  rw [he] at h
  convert h using 1
  have hd : density g μ t = HeatEquation.density (μ.map M) (2*t) :=
    funext (density_eq_heat g hg μ t)
  simp only [hd]

def relativeLogLikelihood (g : E → E) (μ : Measure E) (t : ℝ) (W : E → ℝ) (y : E) : ℝ :=
  Real.log (density g μ t y)+W y

/-- Exact density tilt into the same normalized Gibbs reference as the
source. The coefficient of the log ratio is one; dropping log Z is an
additive constant and does not change either the tilt or the score. -/
theorem euler_eq_gibbs_tilt (g : E → E) (hg : Measurable g) (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) {W : E → ℝ} (hW : ContDiff ℝ 1 W)
    (hWI : Integrable (fun y => Real.exp (-W y)) (volume : Measure E)) :
    let ell := relativeLogLikelihood g μ t W
    ContDiff ℝ 1 ell ∧
    Integrable (fun y => Real.exp (ell y)) (gibbs W) ∧
    (gibbs W).tilted ell = interpolationLaw g t μ := by
  intro ell
  have ⟨hpc,hpp⟩ := density_contDiff_pos g hg μ ht
  have hp' : ContDiff ℝ 1 (density g μ t) := hpc.of_le (by norm_num)
  have hell : ContDiff ℝ 1 ell := (hp'.log (fun y => (hpp y).ne')).add hW
  have hpi := gibbs_probability hWI
  have hZ := partition_pos hW.continuous hWI
  have hZ' : 0 < ∫ x, Real.exp (-W x) ∂(volume : Measure E) := hZ
  have hK := lmcStep_markov g hg t
  have hpProb : IsProbabilityMeasure (interpolationLaw g t μ) := inferInstanceAs
    (IsProbabilityMeasure (lmcStep g t ∘ₘ μ))
  have hpD := law_eq_withDensity g hg μ ht
  have hpI : Integrable (density g μ t) (volume : Measure E) := by
    have hM : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
    have hμ : IsProbabilityMeasure (μ.map (eulerMean g t)) :=
      (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
    rw [show density g μ t = HeatEquation.density (μ.map (eulerMean g t)) (2*t) by
      funext y; exact density_eq_heat g hg μ t y]
    exact HeatEquation.density_integrable_volume _ (by positivity)
  have hpInt : (∫ x, density g μ t x ∂(volume : Measure E)) = 1 := by
    have hu := measure_univ (μ:=interpolationLaw g t μ)
    have hpp' : ∀ᵐ y ∂(volume : Measure E), 0 ≤ density g μ t y :=
      Eventually.of_forall fun y => (hpp y).le
    rw [hpD,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpI hpp'] at hu
    have hnn : 0 ≤ ∫ y, density g μ t y ∂(volume : Measure E) :=
      integral_nonneg fun y => (hpp y).le
    exact (ENNReal.ofReal_eq_ofReal_iff hnn (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hu)
  have hMeas : Measurable (fun y => ENNReal.ofReal (Real.exp (-W y)/partition W)) := by
    have h := hW.continuous
    fun_prop
  have hellI : Integrable (fun y => Real.exp (ell y)) (gibbs W) := by
    rw [gibbs, Measure.tilted]
    unfold partition at hMeas
    rw [integrable_withDensity_iff hMeas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hEq : (fun y => (ENNReal.ofReal (Real.exp (-W y)/(∫ x, Real.exp (-W x)))).toReal •
        Real.exp (ell y)) = fun y => density g μ t y / partition W := by
      funext y
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) hZ'.le)]
      change Real.exp (-W y)/(partition W)*Real.exp (Real.log (density g μ t y)+W y) = _
      rw [Real.exp_add, Real.exp_log (hpp y)]
      rw [show Real.exp (-W y)/partition W*(density g μ t y*Real.exp (W y)) =
        (Real.exp (-W y)*Real.exp (W y))*(density g μ t y/partition W) by ring]
      rw [← Real.exp_add, neg_add_cancel,Real.exp_zero,one_mul]
    have he : (fun y => Real.exp (ell y)*(ENNReal.ofReal (Real.exp (-W y)/
        (∫ x, Real.exp (-W x)))).toReal) = fun y => density g μ t y/partition W := by
      simpa only [smul_eq_mul,mul_comm] using hEq
    rw [he]
    exact hpI.div_const _
  refine ⟨hell,hellI,?_⟩
  rw [gibbs, tilted_tilted hWI]
  have he : (fun y => -W y) + ell = fun y => Real.log (density g μ t y) := by
    funext y
    simp only [Pi.add_apply,ell,relativeLogLikelihood]
    ring
  rw [he, Measure.tilted, hpD]
  simp_rw [Real.exp_log (hpp _)]
  rw [hpInt]
  simp

/-- The relative Fisher information uses the derivative of exactly the
likelihood above. No bounded-score hypothesis is needed. -/
theorem euler_relative_score_sq_integrable (g : E → E) (hg : Measurable g)
    (μ : Measure E) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    {W : E → ℝ} (hW : ContDiff ℝ 1 W)
    (hWI : Integrable (fun y => ‖fderiv ℝ W y‖^2) (interpolationLaw g t μ)) :
    Integrable (fun y => ‖fderiv ℝ (relativeLogLikelihood g μ t W) y‖^2)
      (interpolationLaw g t μ) := by
  let p := density g μ t
  have ⟨hpc,hpp⟩ := density_contDiff_pos g hg μ ht
  have hpl : ContDiff ℝ 1 (fun y => Real.log (p y)) :=
    (hpc.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).log (fun y => (hpp y).ne')
  have hL : ContDiff ℝ 1 (relativeLogLikelihood g μ t W) := hpl.add hW
  have hpi := euler_score_sq_integrable g hg μ ht
  have hend : Integrable (fun y => 2*‖fderiv ℝ (fun z => Real.log (p z)) y‖^2+2*‖fderiv ℝ W y‖^2)
      (interpolationLaw g t μ) := (hpi.const_mul 2).add (hWI.const_mul 2)
  have hLc := hL.continuous_fderiv (by norm_num)
  refine hend.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have he : fderiv ℝ (relativeLogLikelihood g μ t W) y =
      fderiv ℝ (fun z => Real.log (p z)) y + fderiv ℝ W y :=
    fderiv_add (hpl.differentiable (by norm_num) y) (hW.differentiable (by norm_num) y)
  rw [he]
  let u := fderiv ℝ (fun z => Real.log (p z)) y
  let v := fderiv ℝ W y
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  change ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2
  nlinarith only [h, sq_nonneg (‖u‖-‖v‖)]


/-- Weak first-order IBP on the genuine positive observation density,
in a single orthonormal direction. This is the C¹,¹-compatible
version of the score-moment inequality used in Chewi Lemma 4.2.6. -/
theorem score_moment_coordinate {p f : E → ℝ} (hp : ContDiff ℝ 1 p) (hpp : ∀ y, 0 < p y)
    {L : ℝ≥0} (hf : LipschitzWith L f) (v : E)
    (hF : MemLp f 2 (RelativeDeBruijn.densityLaw volume p))
    (hU : MemLp (fun y => fderiv ℝ (fun z => Real.log (p z)) y v) 2
      (RelativeDeBruijn.densityLaw volume p))
    [IsProbabilityMeasure (RelativeDeBruijn.densityLaw (volume : Measure E) p)] :
    (∫ y, (f y)^2 ∂RelativeDeBruijn.densityLaw volume p) ≤
      (∫ y, (f y+fderiv ℝ (fun z => Real.log (p z)) y v)^2
        ∂RelativeDeBruijn.densityLaw volume p)+2*(L:ℝ)*‖v‖ := by
  let μ := RelativeDeBruijn.densityLaw (volume : Measure E) p
  let U := fun y => fderiv ℝ (fun z => Real.log (p z)) y v
  let D := fun y => fderiv ℝ f y v
  let R := fun y => f y+U y
  have hμ : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (RelativeDeBruijn.densityLaw (volume : Measure E) p))
  have hMeas : Measurable (fun y => ENNReal.ofReal (p y)) := hp.continuous.measurable.ennreal_ofReal
  have hFin : ∀ᵐ y ∂(volume : Measure E), ENNReal.ofReal (p y) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hWeighted {F : E → ℝ} (hI : Integrable F μ) :
      Integrable (fun y => p y * F y) (volume : Measure E) := by
    have h := (integrable_withDensity_iff hMeas hFin).mp hI
    simpa only [ENNReal.toReal_ofReal (hpp _).le,mul_comm] using h
  have hIntegral (F : E → ℝ) :
      (∫ y, F y ∂μ) = ∫ y, p y * F y := by
    unfold μ RelativeDeBruijn.densityLaw
    rw [integral_withDensity_eq_integral_toReal_smul hMeas hFin]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change (ENNReal.ofReal (p y)).toReal • F y = p y * F y
    rw [ENNReal.toReal_ofReal (hpp y).le, smul_eq_mul]
  have hPLog : ContDiff ℝ 1 (fun y => Real.log (p y)) := hp.log (fun y => (hpp y).ne')
  have hPLogd (y : E) : fderiv ℝ p y v = p y * U y := by
    have h := (((hp.differentiable (by norm_num) y).hasFDerivAt).log (hpp y).ne').fderiv
    unfold U
    rw [h, smul_apply,smul_eq_mul]
    field_simp [(hpp y).ne']
  have hF1 := hF.integrable (by norm_num)
  have hFU : Integrable (fun y => f y * U y) μ := hF.integrable_mul hU
  have hDF (y : E) : ‖D y‖ ≤ (L:ℝ)*‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hDm : Measurable D := by
    unfold D
    exact (measurable_fderiv ℝ (f:=f)).apply_continuousLinearMap v
  have hD : Integrable D μ := Integrable.of_bound hDm.aestronglyMeasurable
    ((L:ℝ)*‖v‖) (Eventually.of_forall hDF)
  have hDint : (∫ y, D y ∂μ) = -(∫ y, f y*U y ∂μ) := by
    have h1 : Integrable (fun y => f y * p y) volume := by
      simpa only [mul_comm] using hWeighted hF1
    have h2 : Integrable (fun y => f y * fderiv ℝ p y v) volume := by
      simp_rw [hPLogd, show ∀ x y z : ℝ, x*(y*z)=y*(x*z) from fun _ _ _ => by ring]
      exact hWeighted hFU
    have h3 : Integrable (fun y => fderiv ℝ f y v * p y) volume := by
      simpa only [D,mul_comm] using hWeighted hD
    have h := PosteriorWeakIBP.weak_ibp hf v hp h1 h2 h3
    simp_rw [hPLogd, show ∀ x y z : ℝ, x*(y*z)=y*(x*z) from fun _ _ _ => by ring] at h
    rw [hIntegral D, hIntegral (fun y => f y*U y)]
    simpa only [D,mul_comm (p _)] using h
  have hDle : (∫ y, D y ∂μ) ≤ (L:ℝ)*‖v‖ := by
    refine (integral_mono hD (integrable_const _) (fun y => (le_abs_self _).trans (hDF y))).trans_eq ?_
    simp
  have hR : MemLp R 2 μ := hF.add hU
  have hRR : Integrable (fun y => (R y)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR
  have hFF : Integrable (fun y => (f y)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hPt (y : E) : -(f y*U y) ≥ ((f y)^2-(R y)^2)/2 := by
    unfold R
    nlinarith only [sq_nonneg (U y)]
  have hi := integral_mono ((hFF.sub hRR).div_const 2) hFU.neg hPt
  simp only [Pi.sub_apply,Pi.neg_apply,integral_div,integral_sub hFF hRR,integral_neg] at hi
  change (∫ y, (f y)^2 ∂μ) ≤ (∫ y, (R y)^2 ∂μ)+2*(L:ℝ)*‖v‖
  nlinarith only [hi,hDint,hDle]


/-- Sum the weak coordinate identities in an actual orthonormal basis.
The Hessian term is d even though the input potential need only be
differentiable with Lipschitz gradient. -/
theorem euler_score_moment_bound (g : E → E) (hg : Measurable g) (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) {W : E → ℝ} (hW : ContDiff ℝ 1 W)
    (hWL : LipschitzWith 1 (fderiv ℝ W))
    (hWI : Integrable (fun y => ‖fderiv ℝ W y‖^2) (interpolationLaw g t μ)) :
    (∫ y, ‖fderiv ℝ W y‖^2 ∂interpolationLaw g t μ) ≤
      (∫ y, ‖fderiv ℝ (relativeLogLikelihood g μ t W) y‖^2 ∂interpolationLaw g t μ)+
        2*(Module.finrank ℝ E : ℝ) := by
  let p := density g μ t
  let P := interpolationLaw g t μ
  let b := stdOrthonormalBasis ℝ E
  let D := fderiv ℝ W
  let S := fderiv ℝ (fun y => Real.log (p y))
  let R := fderiv ℝ (relativeLogLikelihood g μ t W)
  have hK := lmcStep_markov g hg t
  have hpProb : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure ((lmcStep g t) ∘ₘ μ))
  have hpD : P = RelativeDeBruijn.densityLaw volume p := law_eq_withDensity g hg μ ht
  have hpProb' : IsProbabilityMeasure (RelativeDeBruijn.densityLaw (volume : Measure E) p) := hpD ▸ hpProb
  have ⟨hpc,hpp⟩ := density_contDiff_pos g hg μ ht
  have hpl : ContDiff ℝ 1 (fun y => Real.log (p y)) :=
    (hpc.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).log (fun y => (hpp y).ne')
  have hSI : Integrable (fun y => ‖S y‖^2) P := euler_score_sq_integrable g hg μ ht
  have hRI : Integrable (fun y => ‖R y‖^2) P := euler_relative_score_sq_integrable g hg μ ht hW hWI
  have hR (y : E) : R y = D y+S y := by
    change fderiv ℝ ((fun y => Real.log (p y))+W) y = _
    rw [fderiv_add (hpl.differentiable (by norm_num) y) (hW.differentiable (by norm_num) y)]
    exact add_comm _ _
  have hDc : Continuous D := hW.continuous_fderiv (by norm_num)
  have hSc : Continuous S := hpl.continuous_fderiv (by norm_num)
  have hRc : Continuous R := by
    rw [show R = fun y => D y+S y from funext hR]
    exact hDc.add hSc
  have hcomp {A : E → E →L[ℝ] ℝ} (hA : Continuous A) (hAI : Integrable (fun y => ‖A y‖^2) P)
      (i : Fin (Module.finrank ℝ E)) : Integrable (fun y => (A y (b i))^2) P := by
    have hm : Measurable (fun y => A y (b i)) := (hA.clm_apply continuous_const).measurable
    refine hAI.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx := (A y).le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one, mul_one] at hx
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hcD (i : Fin (Module.finrank ℝ E)) := hcomp hDc hWI i
  have hcS (i : Fin (Module.finrank ℝ E)) := hcomp hSc hSI i
  have hcR (i : Fin (Module.finrank ℝ E)) := hcomp hRc hRI i
  have hbound (i : Fin (Module.finrank ℝ E)) :
      (∫ y, (D y (b i))^2 ∂P) ≤ (∫ y, (R y (b i))^2 ∂P)+2 := by
    let f := fun y => D y (b i)
    let v := b i
    have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
      change ‖D x v-D y v‖ ≤ _
      rw [← sub_apply]
      have hz := (D x-D y).le_opNorm v
      rw [show ‖v‖ = 1 from b.orthonormal.norm_eq_one i,mul_one] at hz
      exact hz.trans (by simpa only [NNReal.coe_one,one_mul] using hWL.norm_sub_le x y)
    have hF : MemLp f 2 P := (memLp_two_iff_integrable_sq_norm
      (hDc.clm_apply continuous_const).aestronglyMeasurable).mpr
      (by simpa only [f,Real.norm_eq_abs,sq_abs] using hcD i)
    have hU : MemLp (fun y => S y v) 2 P := (memLp_two_iff_integrable_sq_norm
      (hSc.clm_apply continuous_const).aestronglyMeasurable).mpr
      (by simpa only [v,Real.norm_eq_abs,sq_abs] using hcS i)
    rw [hpD] at hF hU
    have h := score_moment_coordinate (hpc.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)) hpp hf v hF hU
    have he :
      (∫ y, (f y)^2 ∂(RelativeDeBruijn.densityLaw volume p)) ≤
        (∫ y, (f y+S y v)^2 ∂(RelativeDeBruijn.densityLaw volume p))+2 := by
      simpa only [S,NNReal.coe_one,mul_one,v,b.orthonormal.norm_eq_one] using h
    rw [← hpD] at he
    simpa only [hR,add_apply,f,v] using he
  change (∫ y, ‖D y‖^2 ∂P) ≤ (∫ y, ‖R y‖^2 ∂P)+2*(Module.finrank ℝ E : ℝ)
  simp_rw [b.norm_dual]
  rw [integral_finsetSum _ (fun i _ => hcD i),integral_finsetSum _ (fun i _ => hcR i)]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hbound i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at h
  exact h


/-- Sharp entropy–Fisher relation for the actual Euler interpolation and
Gibbs reference. The score input is the genuine likelihood derivative
whose square integrability is proved above. -/
theorem euler_kl_le_fisher [Nontrivial E] (g : E → E) (hg : Measurable g)
    (μ : Measure E) [IsProbabilityMeasure μ] {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {W : E → ℝ} (hW : ContDiff ℝ 1 W) (hSC : StrongConvexOn univ m W)
    (hWZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hWI : Integrable (fun x => ‖fderiv ℝ W x‖^2) (interpolationLaw g t μ)) :
    (InformationTheory.klDiv (interpolationLaw g t μ) (gibbs W)).toReal ≤
      (∫ x, ‖fderiv ℝ (relativeLogLikelihood g μ t W) x‖^2 ∂interpolationLaw g t μ)/(2*m) := by
  let ell := relativeLogLikelihood g μ t W
  have ⟨hEll,hIT,hEq⟩ := euler_eq_gibbs_tilt g hg μ ht hW hWZ
  have h := GibbsLowerCurvatureLogSobolev.gibbs_kl_tilted_lowerOnly hm hW.continuous hSC hEll hIT
  have hI := euler_relative_score_sq_integrable g hg μ ht hW hWI
  unfold GibbsLikelihoodLogSobolev.likelihoodFisher at h
  rw [hEq,← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at h
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hh


end
end ColdStartV13.EulerMixtureFisher
