import ColdStartV13.GibbsTransportAllLaws
import ColdStartV13.HeatPosteriorUpper
import ColdStartV13.V13PosteriorKL

/-!
# V13 posterior Wasserstein nonexpansion (Eq. posterior-lipschitz)
The added Gaussian contributes curvature r⁻² to each posterior. The
proved all-laws Gibbs T₂ gives the first inequality in the actual
coupling definition, and the already checked KL estimate gives the
second. Both constants match the manuscript after multiplying by two.
-/
namespace ColdStartV13.V13PosteriorTransport
open MeasureTheory InformationTheory Set GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open ColdStartV13.TransportFromLSI ColdStartV13.GibbsTransportAllLaws
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem posterior_T2_of_convex_prior {V : E → ℝ}
    (hV : ContDiff ℝ 1 V) (hconv : ConvexOn ℝ (univ : Set E) V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y y' : E) :
    primalHalfW2Sq (posterior (gibbs V) r y) (posterior (gibbs V) r y') ≤
      ENNReal.ofReal (r^2)*klDiv (posterior (gibbs V) r y) (posterior (gibbs V) r y') := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let U := posteriorPotential V (r^2) y'
  have hI : Integrable (fun x => Real.exp (-U x)) (volume : Measure E) :=
    posteriorPotential_integrable V hV hIV (sq_pos_of_pos hr) y'
  have hU : Continuous U := (posteriorPotential_contDiff V hV (r^2) y').continuous
  have hconv0 : StrongConvexOn (univ : Set E) 0 V := by
    rw [strongConvexOn_iff_convex]
    simpa using hconv
  have hUsc : StrongConvexOn (univ : Set E) (r^2)⁻¹ U := by
    simpa only [zero_add] using posteriorPotential_strongConvexOn V hconv0 (r^2) y'
  have heq : posterior (gibbs V) r y' = gibbs U := by
    simpa only [Real.sqrt_sq hr.le] using posterior_eq_gibbs_potential V hIV (sq_pos_of_pos hr) y'
  have heqy : posterior (gibbs V) r y = gibbs (posteriorPotential V (r^2) y) := by
    simpa only [Real.sqrt_sq hr.le] using posterior_eq_gibbs_potential V hIV (sq_pos_of_pos hr) y
  let : IsProbabilityMeasure (posterior (gibbs V) r y) :=
    heqy.symm ▸ gibbs_probability (posteriorPotential_integrable V hV hIV (sq_pos_of_pos hr) y)
  have h := gibbs_quadraticTransport_all (posterior (gibbs V) r y) (by positivity : 0 < (r^2)⁻¹) hU hUsc
  rw [← heq] at h
  have hmul := mul_le_mul_right h (ENNReal.ofReal (r^2))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),
    ENNReal.ofReal_one,one_mul] at hmul
  exact hmul

theorem v13_posterior_transport_nonexpansion {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y y' : E) :
    let p := gibbs (scaledPotential U a)
    primalHalfW2Sq (posterior p r y) (posterior p r y') ≤
        ENNReal.ofReal (r^2)*klDiv (posterior p r y) (posterior p r y') ∧
      ENNReal.ofReal (r^2)*klDiv (posterior p r y) (posterior p r y') ≤
        ENNReal.ofReal (‖y-y'‖^2/2) := by
  intro p
  let V := scaledPotential U a
  have hUV : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr
    ⟨hd, (show LipschitzWith 1 (fderiv ℝ U) from LipschitzWith.of_dist_le_mul
      fun x y => by simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hLip x y).continuous⟩
  have hV : ContDiff ℝ 1 V := hUV.comp (contDiff_const.smul contDiff_id)
  have hconv : ConvexOn ℝ (univ : Set E) U := hsc.convexOn (fun _ => by positivity)
  have hVc : ConvexOn ℝ (univ : Set E) V := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ t s ht hs hts
    dsimp only [V,scaledPotential]
    rw [smul_add,smul_comm (Real.sqrt a) t,smul_comm (Real.sqrt a) s]
    exact hconv.2 (mem_univ _) (mem_univ _) ht hs hts
  have hVI : Integrable (fun x => Real.exp (-V x)) (volume : Measure E) :=
    scaled_integrable ha (gibbs_integrable_of_mode (by positivity : 0 < κ⁻¹) hsc hd.continuous x₀ hmode)
  refine ⟨posterior_T2_of_convex_prior hV hVc hVI hr y y',?_⟩
  have h := v13_posterior_kl_upper hk ha hr hr1 hsc hd hLip x₀ hmode y y'
  refine (mul_le_mul_right h (ENNReal.ofReal (r^2))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  field_simp

end
end ColdStartV13.V13PosteriorTransport
