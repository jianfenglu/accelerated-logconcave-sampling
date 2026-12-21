import ColdStartV13.GaussianConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiated directional posterior jets (v13 Appendix A)

The law is the actual prior-relative Gaussian posterior from §2, not
an assumed smooth family. Gaussian damping under any probability
prior gives exponential-times-polynomial domination. This licenses
the differentiation of normalized force moments along an affine
motion of the observation and gives the first two directional
cumulant identities. It does not prove the all-split tensor bounds.
-/

namespace ColdStartV13.PosteriorJets

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal

noncomputable section

section Generic

variable {X : Type*} [MeasurableSpace X]

private theorem tilted_add_const_eq (μ : Measure X) (W : X → ℝ) (c : ℝ) :
    μ.tilted (fun a => W a+c) = μ.tilted W := by
  unfold Measure.tilted
  congr 1
  funext a
  simp only [Real.exp_add, integral_mul_const]
  congr 1
  rw [mul_comm (Real.exp (W a)), mul_comm _ (Real.exp c), mul_div_mul_left _ _ (Real.exp_ne_zero c)]

def jet (p : Measure X) (B T : X → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ a, B a * T a^n * Real.exp (t*T a) ∂p

def envelope (B T : X → ℝ) (n : ℕ) (R : ℝ) (a : X) : ℝ :=
  |B a| * |T a|^n * Real.exp (R*|T a|)

omit [MeasurableSpace X] in
private theorem jet_integrand_le {B T : X → ℝ} {t R : ℝ} (hR : |t| ≤ R) (n : ℕ) (a : X) :
    ‖B a * T a^n * Real.exp (t*T a)‖ ≤ envelope B T n R a := by
  simp only [envelope, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  have h : t*T a ≤ R*|T a| := (le_abs_self (t*T a)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hR (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)

/-- Ordinary scalar differentiation under the integral for every jet.
Only honest integral envelopes, not differentiability, are inputs. -/
theorem hasDerivAt_jet (p : Measure X) (B T : X → ℝ)
    (hB : Measurable B) (hT : Measurable T)
    (hInt : ∀ n R, 0 ≤ R → Integrable (envelope B T n R) p)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (jet p B T n) (jet p B T (n+1) t) t := by
  have hm (j : ℕ) (s : ℝ) :
      AEStronglyMeasurable (fun a => B a*T a^j*Real.exp (s*T a)) p := by
    exact ((hB.mul (hT.pow_const j)).mul (Real.continuous_exp.measurable.comp (measurable_const.mul hT))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := envelope B T (n+1) (|t|+1))
    (F := fun s a => B a*T a^n*Real.exp (s*T a))
    (F' := fun s a => B a*T a^(n+1)*Real.exp (s*T a))
    (Metric.ball_mem_nhds t (by norm_num : 0 < (1 : ℝ)))
    (.of_forall (hm n)) ((hInt n |t| (abs_nonneg _)).mono' (hm n t)
      (ae_of_all _ (jet_integrand_le le_rfl n))) (hm (n+1) t) ?_
    (hInt _ _ (by positivity)) ?_).2
  · refine ae_of_all _ (fun a s hs => jet_integrand_le ?_ _ _)
    have hd : |s-t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hat : |s| ≤ |s-t|+|t| := by simpa only [sub_add_cancel] using abs_add_le (s-t) t
    linarith
  · refine ae_of_all _ (fun a s _ => ?_)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id s).mul_const (T a)).exp).const_mul (B a*T a^n)

end Generic

section Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open GaussianConvolution

def obsCoordinate (r : ℝ) (y v : E) (a : E) : ℝ :=
  inner ℝ (a-y) v / r^2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_obsCoordinate (r : ℝ) (y v : E) : Continuous (obsCoordinate r y v) :=
  ((continuous_id.sub continuous_const).inner continuous_const).div_const _

omit [InnerProductSpace ℝ E] in
private theorem gauss_integrable (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (y : E) :
    Integrable (fun a => Real.exp (-‖a-y‖^2/(2*r^2))) μ := by
  have hm : Measurable (fun a => Real.exp (-‖a-y‖^2/(2*r^2))) := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun a => ?_))
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- Completing the square identifies motion of the Gaussian observation
with the exact exponential tilt of its posterior at the base point. -/
theorem posterior_move_eq_tilt (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) (t : ℝ) :
    posterior μ r (y+t • v) =
      (posterior μ r y).tilted (fun a => t*obsCoordinate r y v a) := by
  unfold posterior
  rw [tilted_tilted (gauss_integrable μ r y)]
  let W : E → ℝ := (fun a => -‖a-y‖^2/(2*r^2)) + (fun a => t*obsCoordinate r y v a)
  have he : (fun a => -‖a-(y+t • v)‖^2/(2*r^2)) =
      (fun a => W a + -t^2*‖v‖^2/(2*r^2)) := by
    funext a
    rw [show a-(y+t • v)=(a-y)-t • v by abel, norm_sub_sq_real, norm_smul,
      real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [W, Pi.add_apply, obsCoordinate]
    field_simp [hr.ne']; ring
  rw [he, tilted_add_const_eq]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem obs_abs_le {r : ℝ} (_hr : 0 < r) (y v a : E) :
    |obsCoordinate r y v a| ≤ (‖v‖/r^2)*‖a-y‖ := by
  rw [obsCoordinate, abs_div, abs_of_nonneg (sq_nonneg r)]
  calc
    _ ≤ (‖a-y‖*‖v‖)/r^2 := div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
    _ = _ := by ring

/-- Under the actual Gaussian posterior, all needed exponential and
polynomial jet envelopes are integrable for a linearly growing
observable. Only the prior being a probability measure is used. -/
theorem integrable_posterior_envelope (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) {B : E → ℝ} (hB : Measurable B) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ a, |B a| ≤ C*(1+‖a-y‖)) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (envelope B (obsCoordinate r y v) n R) (posterior μ r y) := by
  unfold posterior
  apply (integrable_tilted_iff (gauss_integrable μ r y) _).mpr
  let D := ‖v‖/r^2
  let H := 1+R*D
  let A := C*D^n*((n+1).factorial : ℝ)*Real.exp (1+H^2*r^2/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hm : Measurable (fun a => Real.exp (-‖a-y‖^2/(2*r^2)) *
      envelope B (obsCoordinate r y v) n R a) := by
    unfold envelope
    have hT := (continuous_obsCoordinate r y v).measurable
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable A (ae_of_all _ (fun a => ?_))
  let u := ‖a-y‖
  let T := obsCoordinate r y v a
  have hu : 0 ≤ u := norm_nonneg _
  have ht : |T| ≤ D*u := obs_abs_le hr y v a
  have ht' : |T| ≤ D*(1+u) :=
    ht.trans (mul_le_mul_of_nonneg_left (by linarith) hD)
  have hpow : (1+u)^(n+1) ≤ (((n+1).factorial : ℕ) : ℝ)*Real.exp (1+u) := by
    have h := Real.pow_div_factorial_le_exp (1+u) (by linarith : 0 ≤ 1+u) (n+1)
    exact ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (n+1))).mp h).trans_eq (mul_comm _ _)
  have hexp : -(u^2)/(2*r^2) + (R*(D*u)+(1+u)) ≤ 1+H^2*r^2/2 := by
    have hr2 : 0 < 2*r^2 := by positivity
    apply le_of_sub_nonneg
    have he : (1+H^2*r^2/2) - (-(u^2)/(2*r^2) + (R*(D*u)+(1+u))) =
        (u-H*r^2)^2/(2*r^2) := by
      dsimp [H]
      field_simp [hr.ne']; ring
    rw [he]
    positivity
  change ‖Real.exp (-u^2/(2*r^2)) * (|B a| * |T|^n * Real.exp (R*|T|))‖ ≤ A
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (-u^2/(2*r^2))*
        ((C*(1+u))*((D*(1+u))^n)*Real.exp (R*(D*u))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      gcongr
      exact hGrow a
    _ = (C*D^n)*((1+u)^(n+1))*(Real.exp (-u^2/(2*r^2))*Real.exp (R*(D*u))) := by
      rw [mul_pow,pow_succ]; ring
    _ ≤ (C*D^n)*(((n+1).factorial : ℝ)*Real.exp (1+u))*
        (Real.exp (-u^2/(2*r^2))*Real.exp (R*(D*u))) := by
      gcongr
    _ = (C*D^n*((n+1).factorial : ℝ)) *
        Real.exp (-(u^2)/(2*r^2) + (R*(D*u)+(1+u))) := by
      simp only [Real.exp_add]
      ring
    _ ≤ A := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

/-- The tilted moment of B times the n-th power of the fixed
exponential-family observation coordinate. -/
def posteriorJet (μ : Measure E) (r : ℝ) (y v : E) (B : E → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ a, B a*(obsCoordinate r y v a)^n ∂(posterior μ r (y+t • v))

private theorem posteriorJet_quotient (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y v : E) (B : E → ℝ) (n : ℕ) (t : ℝ) :
    posteriorJet μ r y v B n t =
      jet (posterior μ r y) B (obsCoordinate r y v) n t /
        jet (posterior μ r y) (fun _ => 1) (obsCoordinate r y v) 0 t := by
  rw [posteriorJet, posterior_move_eq_tilt μ hr, integral_tilted, jet, jet, ← integral_div]
  refine integral_congr_ae (ae_of_all _ (fun a => ?_))
  simp only [pow_zero, mul_one, smul_eq_mul]
  ring

private theorem jet_normalizer_pos (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) (t : ℝ) :
    0 < jet (posterior μ r y) (fun _ => 1) (obsCoordinate r y v) 0 t := by
  let p := posterior μ r y
  let T := obsCoordinate r y v
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted (gauss_integrable μ r y)
  have hI : Integrable (fun a => Real.exp (t*T a)) p := by
    have h := integrable_posterior_envelope μ hr y v (B := fun _ => 1)
      measurable_const (C := 1) zero_le_one (fun a => by simp [norm_nonneg]) 0 (abs_nonneg t)
    apply h.mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_obsCoordinate r y v).measurable)).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    have ht : t*T a ≤ |t| * |T a| := by simpa only [abs_mul] using le_abs_self (t*T a)
    change ‖Real.exp (t*T a)‖ ≤ envelope (fun _ => 1) T 0 |t| a
    simp only [Real.norm_of_nonneg (Real.exp_nonneg _), envelope, abs_one, pow_zero, mul_one, one_mul]
    exact Real.exp_le_exp.mpr ht
  simpa only [jet, pow_zero, mul_one, one_mul] using integral_exp_pos hI

/-- Differentiated moment recursion for the actual moving-observation
Gaussian posterior, with no assumed measure-family derivatives. -/
theorem hasDerivAt_posteriorJet (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) {B : E → ℝ} (hB : Measurable B) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ a, |B a| ≤ C*(1+‖a-y‖)) (n : ℕ) (t : ℝ) :
    HasDerivAt (posteriorJet μ r y v B n)
      (posteriorJet μ r y v B (n+1) t -
       posteriorJet μ r y v B n t * posteriorJet μ r y v (fun _ => 1) 1 t) t := by
  let p := posterior μ r y
  let T := obsCoordinate r y v
  let N := jet p B T
  let D := jet p (fun _ => 1) T
  have hT := (continuous_obsCoordinate r y v).measurable
  have hN := hasDerivAt_jet p B T hB hT
    (fun j R hR => integrable_posterior_envelope μ hr y v hB hC hGrow j hR) n t
  have hD := hasDerivAt_jet p (fun _ => 1) T measurable_const hT
    (fun j R hR => integrable_posterior_envelope μ hr y v measurable_const
      (C := 1) zero_le_one (fun a => by simp [norm_nonneg]) j hR) 0 t
  have hDpos : 0 < D 0 t := jet_normalizer_pos μ hr y v t
  have hd := hN.div hD hDpos.ne'
  have hq (G : E → ℝ) (j : ℕ) : posteriorJet μ r y v G j =
      fun s => jet p G T j s / D 0 s :=
    funext (posteriorJet_quotient μ hr y v G j)
  simp_rw [hq]
  change HasDerivAt (fun s => N n s / D 0 s)
    (N (n+1) t / D 0 t - N n t / D 0 t * (D 1 t / D 0 t)) t
  convert hd using 1
  change _ = (N (n+1) t * D 0 t - N n t * D 1 t) / (D 0 t)^2
  field_simp [hDpos.ne']

/-- The second derivative is the third joint cumulant (the explicit
three-slot formula in the one repeated direction). -/
theorem second_deriv_posteriorJet (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) {B : E → ℝ} (hB : Measurable B) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ a, |B a| ≤ C*(1+‖a-y‖)) (t : ℝ) :
    let F := posteriorJet μ r y v B
    let M := posteriorJet μ r y v (fun _ => 1)
    deriv (deriv (F 0)) t =
      F 2 t - 2*F 1 t*M 1 t - F 0 t*M 2 t + 2*F 0 t*(M 1 t)^2 := by
  intro F M
  have h0 (s : ℝ) : deriv (F 0) s = F 1 s - F 0 s*M 1 s :=
    (hasDerivAt_posteriorJet μ hr y v hB hC hGrow 0 s).deriv
  have h1 : HasDerivAt (F 1) (F 2 t - F 1 t*M 1 t) t :=
    hasDerivAt_posteriorJet μ hr y v hB hC hGrow 1 t
  have h0' : HasDerivAt (F 0) (F 1 t - F 0 t*M 1 t) t :=
    hasDerivAt_posteriorJet μ hr y v hB hC hGrow 0 t
  have hM : HasDerivAt (M 1) (M 2 t - M 1 t*M 1 t) t :=
    hasDerivAt_posteriorJet μ hr y v measurable_const (C := 1) zero_le_one
      (fun a => by simp [norm_nonneg]) 1 t
  rw [funext h0]
  have hd := (h1.sub (h0'.mul hM)).deriv
  change deriv (fun s => F 1 s - F 0 s*M 1 s) t = _ at hd
  rw [hd]
  ring

/-- The tested actual score D F(a)[w] meets the growth hypothesis by
the manuscript's Lipschitz gradient assumption. -/
theorem score_posterior_jet (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v w : E) (F : E → ℝ) (hF : ContDiff ℝ 1 F) {l : NNReal}
    (hLip : LipschitzWith l (fderiv ℝ F)) (n : ℕ) (t : ℝ) :
    let B := fun a => fderiv ℝ F a w
    HasDerivAt (posteriorJet μ r y v B n)
      (posteriorJet μ r y v B (n+1) t -
       posteriorJet μ r y v B n t * posteriorJet μ r y v (fun _ => 1) 1 t) t := by
  intro B
  let C := (‖fderiv ℝ F y‖+(l : ℝ))*‖w‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm : Measurable B :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hF.continuous_fderiv (by norm_num))).measurable
  apply hasDerivAt_posteriorJet μ hr y v hm hC
  intro a
  have hD (x : E) : ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ (l : ℝ)*‖x-y‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y
  calc
    _ ≤ ‖fderiv ℝ F a‖*‖w‖ := (fderiv ℝ F a).le_opNorm w
    _ ≤ (‖fderiv ℝ F y‖ + (l : ℝ)*‖a-y‖)*‖w‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      calc
        ‖fderiv ℝ F a‖ = ‖(fderiv ℝ F a-fderiv ℝ F y)+fderiv ℝ F y‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖fderiv ℝ F a-fderiv ℝ F y‖ + ‖fderiv ℝ F y‖ := norm_add_le _ _
        _ ≤ _ := by linarith [hD a]
    _ ≤ _ := by
      dsimp [C]
      rw [mul_right_comm (‖fderiv ℝ F y‖ + (l : ℝ)) ‖w‖]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
      have hz : 1 ≤ 1+‖a-y‖ := by linarith [norm_nonneg (a-y)]
      calc
        _ ≤ ‖fderiv ℝ F y‖*(1+‖a-y‖) + (l : ℝ)*(1+‖a-y‖) := by
          refine add_le_add ?_ ?_
          · simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left (by linarith) l.coe_nonneg
        _ = _ := by ring

end Posterior

end

end ColdStartV13.PosteriorJets

