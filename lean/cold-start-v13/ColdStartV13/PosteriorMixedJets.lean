import ColdStartV13.PosteriorJets
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Abel

/-!
# Mixed directional derivatives of the actual Gaussian posterior

Each direction may be different. The score-moment algebra remains
closed after differentiation since it permits arbitrary polynomial
growth, and Gaussian localization supplies each needed domination
estimate. No all-split tensor norm or Appell estimate is claimed.
-/

namespace ColdStartV13.PosteriorMixedJets

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.PosteriorJets

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
private theorem gaussian_weight_integrable (μ : Measure E) [IsProbabilityMeasure μ]
    (r : ℝ) (y : E) :
    Integrable (fun a => Real.exp (-‖a-y‖^2/(2*r^2))) μ := by
  have hm : Measurable (fun a => Real.exp (-‖a-y‖^2/(2*r^2))) := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun a => ?_))
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- Measurable observables with polynomial growth in the position. -/
structure Observable (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] where
  val : E → ℝ
  measurable : Measurable val
  exponent : ℕ
  bound : ℝ
  nonneg : 0 ≤ bound
  growth : ∀ a, |val a| ≤ bound*(1+‖a‖)^exponent

instance : CoeFun (Observable E) (fun _ => E → ℝ) := ⟨Observable.val⟩

def Observable.mul (B C : Observable E) : Observable E where
  val a := B a * C a
  measurable := B.measurable.mul C.measurable
  exponent := B.exponent+C.exponent
  bound := B.bound*C.bound
  nonneg := mul_nonneg B.nonneg C.nonneg
  growth a := by
    rw [abs_mul, pow_add]
    exact (mul_le_mul (B.growth a) (C.growth a) (abs_nonneg _) (mul_nonneg B.nonneg (by positivity))).trans_eq (by ring)

def Observable.one : Observable E where
  val _ := 1
  measurable := measurable_const
  exponent := 0
  bound := 1
  nonneg := zero_le_one
  growth _ := by simp

def dirObservable (r : ℝ) (v : E) : Observable E where
  val a := inner ℝ a v / r^2
  measurable := ((continuous_id.inner continuous_const).div_const _).measurable
  exponent := 1
  bound := ‖v‖/r^2
  nonneg := by positivity
  growth a := by
    rw [abs_div, abs_of_nonneg (sq_nonneg r), pow_one]
    calc
      _ ≤ (‖a‖*‖v‖)/r^2 :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
      _ = (‖v‖/r^2)*‖a‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

omit [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem growth_at_center (B : Observable E) (y a : E) :
    |B a| ≤ (B.bound*(1+‖y‖)^B.exponent)*(1+‖a-y‖)^B.exponent := by
  have ht : ‖a‖ ≤ ‖a-y‖+‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a-y) y
  have h : 1+‖a‖ ≤ (1+‖y‖)*(1+‖a-y‖) := by
    nlinarith only [ht, mul_nonneg (norm_nonneg y) (norm_nonneg (a-y))]
  calc
    _ ≤ B.bound*(1+‖a‖)^B.exponent := B.growth a
    _ ≤ B.bound*((1+‖y‖)*(1+‖a-y‖))^B.exponent :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) B.nonneg
    _ = _ := by rw [mul_pow]; ring

omit [InnerProductSpace ℝ E] in
/-- Gaussian prior-relative localization controls every polynomial
observable times every directional exponential envelope. -/
theorem integrable_poly_linear_envelope (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y : E) (B T : Observable E) (hT : T.exponent = 1) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (envelope B T n R) (posterior μ r y) := by
  unfold posterior
  apply (integrable_tilted_iff (gaussian_weight_integrable μ r y) _).mpr
  let D := T.bound*(1+‖y‖)
  let C := B.bound*(1+‖y‖)^B.exponent
  let H := 1+R*D
  let m := B.exponent+n
  let A := C*D^n*(m.factorial : ℝ)*Real.exp (1+R*D+H^2*r^2/2)
  have hD : 0 ≤ D := mul_nonneg T.nonneg (by positivity)
  have hC : 0 ≤ C := mul_nonneg B.nonneg (by positivity)
  have hm : Measurable (fun a => Real.exp (-‖a-y‖^2/(2*r^2)) * envelope B T n R a) := by
    unfold envelope
    have hTa := T.measurable
    have hB := B.measurable
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable A (ae_of_all _ (fun a => ?_))
  let u := ‖a-y‖
  have hu : 0 ≤ u := norm_nonneg _
  have ht : |T a| ≤ D*(1+u) := by simpa only [D,u,hT,pow_one] using growth_at_center T y a
  have hB : |B a| ≤ C*(1+u)^B.exponent := growth_at_center B y a
  have hpow : (1+u)^m ≤ (m.factorial : ℝ)*Real.exp (1+u) := by
    have h := Real.pow_div_factorial_le_exp (1+u) (by linarith : 0 ≤ 1+u) m
    exact ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mp h).trans_eq (mul_comm _ _)
  have hexp : -(u^2)/(2*r^2) + (R*(D*(1+u))+(1+u)) ≤ 1+R*D+H^2*r^2/2 := by
    apply le_of_sub_nonneg
    have he : (1+R*D+H^2*r^2/2) - (-(u^2)/(2*r^2) + (R*(D*(1+u))+(1+u))) =
        (u-H*r^2)^2/(2*r^2) := by
      dsimp [H]
      field_simp [hr.ne']; ring
    rw [he]
    positivity
  change ‖Real.exp (-u^2/(2*r^2)) * (|B a| * |T a|^n * Real.exp (R*|T a|))‖ ≤ A
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (-u^2/(2*r^2))*((C*(1+u)^B.exponent)*
        ((D*(1+u))^n)*Real.exp (R*(D*(1+u)))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      gcongr
    _ = (C*D^n)*(1+u)^m*(Real.exp (-u^2/(2*r^2))*Real.exp (R*(D*(1+u)))) := by
      rw [mul_pow,show m = B.exponent+n from rfl,pow_add]
      ring
    _ ≤ (C*D^n)*((m.factorial : ℝ)*Real.exp (1+u))*
        (Real.exp (-u^2/(2*r^2))*Real.exp (R*(D*(1+u)))) := by
      gcongr
    _ = (C*D^n*(m.factorial : ℝ))*Real.exp (-(u^2)/(2*r^2)+(R*(D*(1+u))+(1+u))) := by
      simp only [Real.exp_add]
      ring
    _ ≤ A := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

theorem integrable_polynomial_envelope (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) (B : Observable E) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (envelope B (dirObservable r v) n R) (posterior μ r y) :=
  integrable_poly_linear_envelope μ hr y B (dirObservable r v) rfl n hR

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem tilted_add_const_eq (μ : Measure E) (W : E → ℝ) (c : ℝ) :
    μ.tilted (fun a => W a+c) = μ.tilted W := by
  unfold Measure.tilted
  congr 1
  funext a
  simp only [Real.exp_add, integral_mul_const]
  congr 1
  rw [mul_comm (Real.exp (W a)), mul_comm _ (Real.exp c), mul_div_mul_left _ _ (Real.exp_ne_zero c)]

/-- Uncentered affine exponential-family coordinates can be used
throughout the mixed derivative chain; centering constants cancel. -/
theorem posterior_move_eq_tilt_uncentered (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y v : E) (t : ℝ) :
    posterior μ r (y+t • v) =
      (posterior μ r y).tilted (fun a => t*dirObservable r v a) := by
  rw [posterior_move_eq_tilt μ hr]
  have he : (fun a => t*obsCoordinate r y v a) =
      (fun a => t*dirObservable r v a + -(t*dirObservable r v y)) := by
    funext a
    change t*(inner ℝ (a-y) v/r^2) = t*(inner ℝ a v/r^2)+ -(t*(inner ℝ y v/r^2))
    rw [inner_sub_left]
    ring
  rw [he, tilted_add_const_eq]

def expect (μ : Measure E) (r : ℝ) (y : E) (B : Observable E) : ℝ :=
  ∫ a, B a ∂(posterior μ r y)

private theorem expect_quotient (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y v : E) (B : Observable E) (t : ℝ) :
    expect μ r (y+t • v) B =
      jet (posterior μ r y) B (dirObservable r v) 0 t /
        jet (posterior μ r y) Observable.one (dirObservable r v) 0 t := by
  rw [expect, posterior_move_eq_tilt_uncentered μ hr, integral_tilted, jet, jet, ← integral_div]
  refine integral_congr_ae (ae_of_all _ (fun a => ?_))
  change (Real.exp (t*dirObservable r v a) /
    (∫ x, Real.exp (t*dirObservable r v x) ∂posterior μ r y)) • B a =
    B a*(dirObservable r v a)^0*Real.exp (t*dirObservable r v a) /
      (∫ x, (1 : ℝ)*(dirObservable r v x)^0*Real.exp (t*dirObservable r v x) ∂posterior μ r y)
  simp only [pow_zero,mul_one,one_mul,smul_eq_mul]
  ring

private theorem normalizer_pos (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (y v : E) (hr : 0 < r) (t : ℝ) :
    0 < jet (posterior μ r y) Observable.one (dirObservable r v) 0 t := by
  let p := posterior μ r y
  let T := dirObservable r v
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted (gaussian_weight_integrable μ r y)
  have hI : Integrable (fun a => Real.exp (t*T a)) p := by
    have h := integrable_polynomial_envelope μ hr y v Observable.one 0 (abs_nonneg t)
    apply h.mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul T.measurable)).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    have ht : t*T a ≤ |t| * |T a| := by simpa only [abs_mul] using le_abs_self (t*T a)
    change ‖Real.exp (t*T a)‖ ≤ envelope Observable.one T 0 |t| a
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    change Real.exp (t*T a) ≤ |(1 : ℝ)| * |T a|^0 * Real.exp (|t| * |T a|)
    simpa only [abs_one, pow_zero, mul_one, one_mul] using Real.exp_le_exp.mpr ht
  change 0 < ∫ a, (1 : ℝ)*(T a)^0*Real.exp (t*T a) ∂p
  simpa only [pow_zero, mul_one, one_mul] using integral_exp_pos hI

/-- Covariance differentiation for every polynomial observable. The
same observation direction need not be used at later steps. -/
theorem hasDerivAt_expect (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) (B : Observable E) :
    HasDerivAt (fun t : ℝ => expect μ r (y+t • v) B)
      (expect μ r y (B.mul (dirObservable r v)) -
        expect μ r y B * expect μ r y (dirObservable r v)) 0 := by
  let T := dirObservable r v
  let p := posterior μ r y
  let N := jet p B T
  let D := jet p Observable.one T
  have hN := hasDerivAt_jet p B T B.measurable T.measurable
    (fun n R hR => integrable_polynomial_envelope μ hr y v B n hR) 0 0
  have hD := hasDerivAt_jet p Observable.one T Observable.one.measurable T.measurable
    (fun n R hR => integrable_polynomial_envelope μ hr y v Observable.one n hR) 0 0
  have hDpos : 0 < D 0 0 := normalizer_pos μ y v hr 0
  have hD0 : D 0 0 = 1 := by
    let : IsProbabilityMeasure p := isProbabilityMeasure_tilted (gaussian_weight_integrable μ r y)
    change (∫ a, (1 : ℝ)*(T a)^0*Real.exp (0*T a) ∂p) = 1
    simp
  have hN0 : N 0 0 = expect μ r y B := by
    change (∫ a, B a*(T a)^0*Real.exp (0*T a) ∂p) = ∫ a, B a ∂p
    simp
  have hN1 : N 1 0 = expect μ r y (B.mul T) := by
    change (∫ a, B a*(T a)^1*Real.exp (0*T a) ∂p) = ∫ a, B a*T a ∂p
    simp
  have hD1 : D 1 0 = expect μ r y T := by
    change (∫ a, (1 : ℝ)*(T a)^1*Real.exp (0*T a) ∂p) = ∫ a, T a ∂p
    simp
  rw [show (fun t : ℝ => expect μ r (y+t • v) B) = (fun s => N 0 s/D 0 s) from
    funext (expect_quotient μ hr y v B)]
  rw [← hN1, ← hN0, ← hD1]
  have hd := hN.div hD hDpos.ne'
  change HasDerivAt _ ((N 1 0*D 0 0-N 0 0*D 1 0)/(D 0 0)^2) 0 at hd
  simpa only [hD0, mul_one, one_pow, div_one] using! hd

/-- A finite expression in posterior moments. Differentiating the
formal expression recursively constructs the moment-cumulant polynomial,
without assuming the derivatives exist. -/
inductive MomentExpr (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] where
  | moment (B : Observable E)
  | add (A B : MomentExpr E)
  | sub (A B : MomentExpr E)
  | mul (A B : MomentExpr E)

def MomentExpr.eval (μ : Measure E) (r : ℝ) (y : E) : MomentExpr E → ℝ
  | .moment B => expect μ r y B
  | .add A B => A.eval μ r y + B.eval μ r y
  | .sub A B => A.eval μ r y - B.eval μ r y
  | .mul A B => A.eval μ r y * B.eval μ r y

def MomentExpr.step (r : ℝ) (v : E) : MomentExpr E → MomentExpr E
  | .moment B => .sub (.moment (B.mul (dirObservable r v))) (.mul (.moment B) (.moment (dirObservable r v)))
  | .add A B => .add (A.step r v) (B.step r v)
  | .sub A B => .sub (A.step r v) (B.step r v)
  | .mul A B => .add (.mul (A.step r v) B) (.mul A (B.step r v))

/-- Evaluating the formal moment recursion is justified by actual
scalar directional differentiation at the observation. -/
theorem hasDerivAt_momentExpr (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y v : E) (A : MomentExpr E) :
    HasDerivAt (fun t : ℝ => A.eval μ r (y+t • v)) ((A.step r v).eval μ r y) 0 := by
  induction A with
  | moment B => exact hasDerivAt_expect μ hr y v B
  | add A B hA hB => exact hA.add hB
  | sub A B hA hB => exact hA.sub hB
  | mul A B hA hB =>
    simpa only [MomentExpr.eval, MomentExpr.step, zero_smul, add_zero] using! hA.mul hB

/-- Successive scalar derivatives along arbitrary specified directions
in the observation space. The head is applied last. -/
def directionalDerivs (xs : List E) (f : E → ℝ) : E → ℝ :=
  match xs with
  | [] => f
  | x :: ys => fun y => deriv (fun t : ℝ => directionalDerivs ys f (y+t • x)) 0

def MomentExpr.steps (r : ℝ) (xs : List E) (A : MomentExpr E) : MomentExpr E :=
  match xs with
  | [] => A
  | x :: ys => (A.steps r ys).step r x

/-- All-order mixed directional moment recursion. The tested score
can be one slot and every remaining direction can be chosen
independently; this is not the repeated-direction shortcut. -/
theorem mixed_derivs_eq_momentExpr (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (xs : List E) (A : MomentExpr E) :
    (directionalDerivs xs (fun y => A.eval μ r y)) =
      fun y => (A.steps r xs).eval μ r y := by
  induction xs with
  | nil => rfl
  | cons x ys ih =>
    funext y
    change deriv (fun t : ℝ => directionalDerivs ys (fun y => A.eval μ r y) (y+t • x)) 0 =
      ((A.steps r ys).step r x).eval μ r y
    rw [ih]
    exact (hasDerivAt_momentExpr μ hr y x (A.steps r ys)).deriv

/-- At the first genuinely mixed order the expansion specializes
to the ordinary three-slot joint cumulant, with distinct position
directions permitted. -/
theorem mixed_two_explicit (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (y u v : E) (B : Observable E) :
    let U := dirObservable r u
    let V := dirObservable r v
    let e := expect μ r y
    directionalDerivs [u,v] (fun z => expect μ r z B) y =
      e ((B.mul V).mul U) - e (B.mul V)*e U - e (B.mul U)*e V -
      e B*e (V.mul U) + 2*e B*e U*e V := by
  intro U V e
  have he := congrFun (mixed_derivs_eq_momentExpr μ hr [u,v] (.moment B)) y
  change directionalDerivs [u,v] (fun z => expect μ r z B) y = _ at he
  rw [he]
  dsimp only [MomentExpr.steps, MomentExpr.step, MomentExpr.eval]
  change (e ((B.mul V).mul U) - e (B.mul V)*e U) -
    ((e (B.mul U) - e B*e U)*e V + e B*(e (V.mul U) - e V*e U)) = _
  ring

/-- The tested prior score is an admissible initial observable for
the all-order recursion, by the manuscript's Lipschitz-gradient
hypothesis. -/
def scoreObservable (F : E → ℝ) (hF : ContDiff ℝ 1 F) {l : NNReal}
    (hLip : LipschitzWith l (fderiv ℝ F)) (w : E) : Observable E where
  val a := fderiv ℝ F a w
  measurable := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
    (hF.continuous_fderiv (by norm_num))).measurable
  exponent := 1
  bound := (‖fderiv ℝ F 0‖+(l : ℝ))*‖w‖
  nonneg := by positivity
  growth a := by
    have hD : ‖fderiv ℝ F a - fderiv ℝ F 0‖ ≤ (l : ℝ)*‖a‖ := by
      simpa only [dist_eq_norm, sub_zero] using hLip.dist_le_mul a 0
    have hx : 1 ≤ 1+‖a‖ := by linarith [norm_nonneg a]
    rw [pow_one]
    calc
      _ ≤ ‖fderiv ℝ F a‖*‖w‖ := (fderiv ℝ F a).le_opNorm w
      _ ≤ (‖fderiv ℝ F 0‖ + (l : ℝ)*‖a‖)*‖w‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
        calc
          ‖fderiv ℝ F a‖ = ‖(fderiv ℝ F a-fderiv ℝ F 0)+fderiv ℝ F 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖fderiv ℝ F a - fderiv ℝ F 0‖ + ‖fderiv ℝ F 0‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      _ ≤ _ := by
        rw [mul_right_comm (‖fderiv ℝ F 0‖+(l : ℝ)) ‖w‖]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
        calc
          _ ≤ ‖fderiv ℝ F 0‖*(1+‖a‖)+(l : ℝ)*(1+‖a‖) := by
            refine add_le_add ?_ ?_
            · simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (norm_nonneg _)
            · exact mul_le_mul_of_nonneg_left (by linarith) l.coe_nonneg
          _ = _ := by ring

/-- Source-facing version of the directional moment identities:
these are the tested derivatives of the actual posterior mean of
the score, for an arbitrary list of position directions. Each
inserted position coordinate is scaled by 1/r² as in Appendix A. -/
theorem mixed_force_directional_derivs (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hLip : LipschitzWith l (fderiv ℝ F)) (w : E)
    (xs : List E) :
    directionalDerivs xs (fun y => ∫ a, fderiv ℝ F a w ∂(posterior μ r y)) =
      fun y => ((MomentExpr.moment (scoreObservable F hF hLip w)).steps r xs).eval μ r y :=
  mixed_derivs_eq_momentExpr μ hr xs (.moment (scoreObservable F hF hLip w))

/-- Joint log-partition with one score coordinate and an independent
vector of linear position tilts, based at a fixed Gaussian posterior. -/
def jointLogPartition (μ : Measure E) (r : ℝ) (base : E)
    (B : Observable E) (d : E) (z : ℝ) : ℝ :=
  Real.log (∫ a, Real.exp (z*B a + dirObservable r d a) ∂posterior μ r base)

/-- The derivative in the score slot of the genuine joint log-partition
equals its posterior expectation at the moved observation. This makes
the all-order moment recursion a cumulant identity, not just formal
differentiation of a polynomial. -/
theorem jointLogPartition_hasDerivAt_score_zero
    (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (base d : E) (B : Observable E) (hB : B.exponent = 1) :
    HasDerivAt (jointLogPartition μ r base B d) (expect μ r (base+d) B) 0 := by
  let p := posterior μ r base
  let q := posterior μ r (base+d)
  let T := dirObservable r d
  let D := ∫ a, Real.exp (T a) ∂p
  let N := jet q Observable.one B 0
  let J := fun z : ℝ => ∫ a, Real.exp (z*B a + T a) ∂p
  let : IsProbabilityMeasure q := isProbabilityMeasure_tilted
    (gaussian_weight_integrable μ r (base+d))
  have hD : 0 < D := by
    have h := normalizer_pos μ base d hr 1
    change 0 < ∫ a, (1 : ℝ)*(T a)^0*Real.exp (1*T a) ∂p at h
    simpa only [pow_zero,mul_one,one_mul] using h
  have hq : q = p.tilted T := by
    simpa only [one_smul,one_mul] using posterior_move_eq_tilt_uncentered μ hr base d 1
  have hQuot (z : ℝ) : N z = J z / D := by
    have h := integral_exp_tilted (μ := p) (⇑T) (fun a => z*B a)
    rw [← hq] at h
    have he : (fun a => Real.exp (((⇑T) + (fun a => z*B a)) a)) =
        (fun a => Real.exp (z*B a + T a)) := by
      funext a
      simp only [Pi.add_apply, add_comm]
    rw [he] at h
    change (∫ a, (1 : ℝ)*(B a)^0*Real.exp (z*B a) ∂q) = _
    simpa only [pow_zero,mul_one,one_mul] using h
  have hJ : J = fun z => D*N z := by
    funext z
    exact ((div_eq_iff hD.ne').mp (hQuot z).symm).trans (mul_comm _ _)
  have hN0 : N 0 = 1 := by
    change (∫ a, (1 : ℝ)*(B a)^0*Real.exp (0*B a) ∂q) = 1
    simp
  have hN : HasDerivAt N (expect μ r (base+d) B) 0 := by
    have h := hasDerivAt_jet q Observable.one B Observable.one.measurable B.measurable
      (fun n R hR => integrable_poly_linear_envelope μ hr (base+d) Observable.one B hB n hR) 0 0
    change HasDerivAt N (∫ a, (1 : ℝ)*(B a)^1*Real.exp (0*B a) ∂q) 0 at h
    simpa only [pow_one,one_mul,zero_mul,Real.exp_zero,mul_one,expect,q] using h
  have hNZ : D*N 0 ≠ 0 := by rw [hN0,mul_one]; exact hD.ne'
  have hh := (hN.const_mul D).log hNZ
  change HasDerivAt (fun z => Real.log (D*N z))
    ((D*expect μ r (base+d) B)/(D*N 0)) 0 at hh
  have hlog : (fun z => Real.log (D*N z)) = jointLogPartition μ r base B d := by
    funext z
    change Real.log (D*N z) = Real.log (J z)
    rw [congrFun hJ z]
  rw [hlog, hN0, mul_one, mul_div_cancel_left₀ _ hD.ne'] at hh
  exact hh

omit [MeasurableSpace E] [BorelSpace E] in
private theorem directionalDerivs_translate (xs : List E) (f : E → ℝ) (base : E) :
    directionalDerivs xs (fun y => f (base+y)) =
      fun y => directionalDerivs xs f (base+y) := by
  induction xs with
  | nil => rfl
  | cons x ys ih =>
    funext y
    change deriv (fun t : ℝ => directionalDerivs ys (fun z => f (base+z)) (y+t • x)) 0 =
      deriv (fun t : ℝ => directionalDerivs ys f ((base+y)+t • x)) 0
    simp only [ih, add_assoc]

/-- The expression computed by the all-order recursion is the mixed
derivative of the actual joint log-partition (the corresponding
joint cumulant). Score insertion is first, followed by any ordered
list of position directions; no distinct direction is identified with
another. -/
theorem mixed_derivs_eq_joint_cumulant
    (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (base : E) (B : Observable E) (hB : B.exponent = 1) (xs : List E) :
    directionalDerivs xs (fun d => deriv (jointLogPartition μ r base B d) 0) 0 =
      ((MomentExpr.moment B).steps r xs).eval μ r base := by
  have he : (fun d => deriv (jointLogPartition μ r base B d) 0) =
      fun d => expect μ r (base+d) B :=
    funext (fun d => (jointLogPartition_hasDerivAt_score_zero μ hr base d B hB).deriv)
  rw [he, directionalDerivs_translate xs (fun w => expect μ r w B) base]
  simp only [add_zero]
  exact congrFun (mixed_derivs_eq_momentExpr μ hr xs (.moment B)) base

/-- Appendix A position-derivative/cumulant identity for the actual
tested posterior force. This checks arbitrary mixed directions and
uses the true joint log-partition, while leaving the split-operator
bounds and transport/clock derivatives separate. -/
theorem force_directional_derivs_eq_cumulant
    (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (base : E) (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hLip : LipschitzWith l (fderiv ℝ F)) (w : E)
    (xs : List E) :
    directionalDerivs xs (fun y => ∫ a, fderiv ℝ F a w ∂(posterior μ r y)) base =
      directionalDerivs xs
        (fun d => deriv (jointLogPartition μ r base (scoreObservable F hF hLip w) d) 0) 0 := by
  rw [mixed_derivs_eq_joint_cumulant μ hr base (scoreObservable F hF hLip w) rfl xs]
  exact congrFun (mixed_force_directional_derivs μ hr F hF hLip w xs) base

end

end ColdStartV13.PosteriorMixedJets

