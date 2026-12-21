import ColdStartV13.HeatEquation
import ColdStartV13.RelativeDeBruijn
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Positive-time Gaussian heat tails

Work on a compact variance window `0 < a ≤ t ≤ b`. A ball with positive
prior mass gives a quadratic lower bound on the log-density and a linear
bound on posterior RMS displacement. Wider-variance densities control
unnormalized derivatives, even for priors without Gaussian tails.
-/

namespace ColdStartV13.HeatTail

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def ballMass (p : Measure E) (R : ℝ) : ℝ :=
  p.real (Metric.closedBall 0 R)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem exists_ballMass_pos (p : Measure E) [IsProbabilityMeasure p] :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < ballMass p R := by
  have hs : (⋃ n : ℕ, Metric.closedBall (0 : E) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, mem_closedBall_zero_iff]
    exact exists_nat_ge ‖x‖
  by_contra! h
  have hnull (n : ℕ) : p (Metric.closedBall 0 (n : ℝ)) = 0 := by
    have hn := h n (Nat.cast_nonneg n)
    change (p (Metric.closedBall 0 (n : ℝ))).toReal ≤ 0 at hn
    have he : (p (Metric.closedBall 0 (n : ℝ))).toReal = 0 :=
      le_antisymm hn ENNReal.toReal_nonneg
    rw [ENNReal.toReal_eq_zero_iff] at he
    rcases he with hz | ht
    · exact hz
    · exact False.elim (measure_ne_top _ _ ht)
  have hno := measure_iUnion_null hnull
  rw [hs, measure_univ] at hno
  exact one_ne_zero hno

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_mono' {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (y x : E) :
    weight u y x ≤ weight v y x := by
  unfold weight
  exact Real.exp_le_exp.mpr (by
    simp only [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left huv (by positivity))))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_le_one' {v : ℝ} (hv : 0 < v) (y x : E) : weight v y x ≤ 1 := by
  unfold weight
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_weight' (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) : Integrable (weight v y) p := by
  have hc : Continuous (weight v y) := by unfold weight; fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ weight v y x from (Real.exp_pos _).le)]
  exact weight_le_one' hv y x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_mul_norm_sq_le' {v : ℝ} (hv : 0 < v) (y x : E) :
    weight v y x * ‖x-y‖^2 ≤ 2*v := by
  let z := ‖x-y‖^2/(2*v)
  have h₁ : z ≤ Real.exp z := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp z)
  have h₂ : Real.exp (-z)*z ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-z)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*v by positivity)
  have hh : z*(2*v) = ‖x-y‖^2 := by dsimp only [z]; field_simp [hv.ne']
  rw [mul_assoc, hh, one_mul] at h₃
  simpa only [z, weight, neg_div] using h₃

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_weight_second' (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) : Integrable (fun x => weight v y x * ‖x-y‖^2) p := by
  have hc : Continuous (fun x => weight v y x * ‖x-y‖^2) := by unfold weight; fun_prop
  refine (integrable_const (2*v)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by unfold weight; positivity)]
  exact weight_mul_norm_sq_le' hv y x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_pos' {a : ℝ} (ha : 0 < a) : 0 < prefactor E a := by
  unfold prefactor
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_anti' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    prefactor E b ≤ prefactor E a := by
  have hb := lt_of_lt_of_le ha hab
  unfold prefactor
  apply pow_le_pow_left₀ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem normalizer_lower_on_window (p : Measure E) [IsProbabilityMeasure p]
    {a u R : ℝ} (ha : 0 < a) (hau : a ≤ u) (_hR : 0 ≤ R) (y : E) :
    ballMass p R * Real.exp (-(‖y‖+R)^2/(2*a)) ≤ normalizer p u y := by
  let S := Metric.closedBall (0:E) R
  let c := Real.exp (-(‖y‖+R)^2/(2*a))
  have hm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have h : ∀ x, S.indicator (fun _ => c) x ≤ weight u y x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      apply le_trans _ (weight_mono' ha hau y x)
      unfold weight c
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hn : ‖x-y‖ ≤ ‖y‖+R := by
        have hnx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
        linarith only [norm_sub_le x y, hnx]
      exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hn) 2) (by positivity)
    · rw [Set.indicator_of_notMem hx]
      exact (Real.exp_pos _).le
  have hi := integral_mono ((integrable_const c).indicator hm)
    (integrable_weight' p (lt_of_lt_of_le ha hau) y) h
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at hi
  exact hi

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_tail_split {a u b r : ℝ}
    (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) (y x : E) :
    weight u y x*‖x-y‖^2 ≤ weight u y x * ((2*b/a)*r^2) +
      (4*b)*Real.exp (-(r^2)/(2*a)) := by
  have hu := lt_of_lt_of_le ha hau
  have hb := lt_of_lt_of_le hu hub
  by_cases h : ‖x-y‖^2 ≤ (2*b/a)*r^2
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ weight u y x from (Real.exp_pos _).le)
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hd : r^2/(2*a) ≤ ‖x-y‖^2/(4*b) := by
      have h' := le_of_not_ge h
      apply (le_div_iff₀ (show 0 < 4*b by positivity)).mpr
      convert h' using 1
      field_simp [ha.ne']
      ring
    have hdu : ‖x-y‖^2/(4*b) ≤ ‖x-y‖^2/(4*u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hub (by positivity))
    have hw : weight (2*u) y x ≤ Real.exp (-(r^2)/(2*a)) := by
      unfold weight
      apply Real.exp_le_exp.mpr
      simp only [neg_div]
      apply neg_le_neg
      convert hd.trans hdu using 1
      ring
    have he : weight u y x = weight (2*u) y x*weight (2*u) y x := by
      unfold weight
      rw [← Real.exp_add]
      congr 1
      field_simp [hu.ne']
      ring
    calc
      weight u y x * ‖x-y‖^2 ≤ weight (2*u) y x*(4*u) := by
        rw [he, mul_assoc]
        have h2 := weight_mul_norm_sq_le' (show 0 < 2*u by positivity) y x
        exact mul_le_mul_of_nonneg_left (by linarith only [h2]) (Real.exp_pos _).le
      _ ≤ (4*b)*Real.exp (-(r^2)/(2*a)) := by
        rw [mul_comm (4*b)]
        exact mul_le_mul hw (mul_le_mul_of_nonneg_left hub (by positivity))
          (by positivity) (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_left (by unfold weight; positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Squared posterior displacement bound in terms of any ball with
positive prior mass, uniformly over a positive variance window. -/
theorem normalized_second_le_on_window (p : Measure E) [IsProbabilityMeasure p]
    {a u b R : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b)
    (hR : 0 ≤ R) (hM : 0 < ballMass p R) (y : E) :
    secondIntegral p u y / normalizer p u y ≤
      (2*b/a)*(‖y‖+R)^2 + 4*b/ballMass p R := by
  have hu := lt_of_lt_of_le ha hau
  have hb := lt_of_lt_of_le hu hub
  let c := Real.exp (-(‖y‖+R)^2/(2*a))
  let K := (2*b/a)*(‖y‖+R)^2
  have hZ := normalizer_lower_on_window p ha hau hR y
  have hz0 : 0 < normalizer p u y := lt_of_lt_of_le (mul_pos hM (Real.exp_pos _)) hZ
  have h :=
    integral_mono (integrable_weight_second' p hu y)
      (((integrable_weight' p hu y).mul_const K).add (integrable_const (4*b*c)))
      (weight_tail_split (r:=‖y‖+R) ha hau hub y)
  change secondIntegral p u y ≤ ∫ x, weight u y x*K + 4*b*c ∂p at h
  rw [integral_add ((integrable_weight' p hu y).mul_const K) (integrable_const (4*b*c)),
    integral_mul_const, integral_const, probReal_univ, one_smul] at h
  have hh : 4*b*c ≤ (4*b/ballMass p R)*normalizer p u y := by
    have hmul := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 4*b/ballMass p R by positivity)
    have hc : (4*b/ballMass p R)*(ballMass p R*c) = 4*b*c := by field_simp [hM.ne']
    change (4*b/ballMass p R)*(ballMass p R*c) ≤ _ at hmul
    rwa [hc] at hmul
  apply (div_le_iff₀ hz0).mpr
  change secondIntegral p u y ≤ (K+4*b/ballMass p R)*normalizer p u y
  rw [add_mul]
  exact h.trans (by
    change normalizer p u y*K+4*b*c ≤ _
    rw [mul_comm (normalizer p u y) K]
    exact add_le_add_right hh _)

def growth1 (y : E) : ℝ := 1+‖y‖

def growth2 (y : E) : ℝ := (growth1 y)^2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth1_ge_one (y : E) : 1 ≤ growth1 y :=
  le_add_of_nonneg_right (norm_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth2_ge_one (y : E) : 1 ≤ growth2 y := by
  unfold growth2
  have h := growth1_ge_one y
  nlinarith only [h]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth1_le_growth2 (y : E) : growth1 y ≤ growth2 y := by
  unfold growth2
  have h := growth1_ge_one y
  nlinarith only [h]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem radius_square_le (y : E) {R : ℝ} (hR : 0 ≤ R) :
    (‖y‖+R)^2 ≤ (1+R)^2*growth2 y := by
  have h : ‖y‖+R ≤ (1+R)*growth1 y := by
    unfold growth1
    nlinarith only [mul_nonneg (norm_nonneg y) hR]
  simpa only [mul_pow, growth2] using pow_le_pow_left₀ (by positivity : 0 ≤ ‖y‖+R) h 2

omit [FiniteDimensional ℝ E] in
private theorem density_upper (p : Measure E) [IsProbabilityMeasure p]
    {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) (y : E) :
    density p u y ≤ prefactor E a := by
  have hu := lt_of_lt_of_le ha hau
  have hz : normalizer p u y ≤ 1 := by
    have hs := integral_mono (integrable_weight' p hu y) (integrable_const (1 : ℝ))
      (weight_le_one' hu y)
    simpa only [normalizer, integral_const, probReal_univ, one_smul] using hs
  exact (mul_le_mul_of_nonneg_left hz (prefactor_pos' hu).le).trans
    (by rw [mul_one]; exact prefactor_anti' ha hau)

omit [FiniteDimensional ℝ E] in
private theorem density_lower (p : Measure E) [IsProbabilityMeasure p]
    {a u b R : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) (hR : 0 ≤ R) (y : E) :
    (prefactor E b * ballMass p R) * Real.exp (-(‖y‖+R)^2/(2*a)) ≤ density p u y := by
  have hu := lt_of_lt_of_le ha hau
  have hg : 0 ≤ ballMass p R := ENNReal.toReal_nonneg
  rw [mul_assoc]
  exact mul_le_mul (prefactor_anti' hu hub) (normalizer_lower_on_window p ha hau hR y)
    (mul_nonneg hg (Real.exp_pos _).le) (prefactor_pos' hu).le

/-- Quadratic control of the absolute log of both smoothed densities
can be obtained independently, from any positive mass ball. -/
theorem log_density_le_growth (p : Measure E) [IsProbabilityMeasure p]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u ∈ Set.Icc a b, ∀ y, |Real.log (density p u y)| ≤ C*growth2 y := by
  obtain ⟨R, hR, hM⟩ := exists_ballMass_pos p
  let c := prefactor E b * ballMass p R
  let A := |Real.log c| + |Real.log (prefactor E a)| + (1+R)^2/(2*a)
  have hc : 0 < c := mul_pos (prefactor_pos' (lt_of_lt_of_le ha hab)) hM
  refine ⟨A+1, by dsimp only [A]; positivity, ?_⟩
  intro u hu y
  have hup := lt_of_lt_of_le ha hu.1
  have hC := (gaussian_density_contDiff_pos p hup).2 y
  have hUpper := Real.log_le_log hC (density_upper p ha hu.1 y)
  have hLower := Real.log_le_log (mul_pos hc (Real.exp_pos _))
    (density_lower p ha hu.1 hu.2 hR y)
  change Real.log (c*Real.exp (-(‖y‖+R)^2/(2*a))) ≤ _ at hLower
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hLower
  have hRadius : (‖y‖+R)^2/(2*a) ≤ ((1+R)^2/(2*a))*growth2 y := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (radius_square_le y hR) (by positivity)
  have hc1 := mul_le_mul_of_nonneg_left (growth2_ge_one y) (abs_nonneg (Real.log c))
  have hc2 := mul_le_mul_of_nonneg_left (growth2_ge_one y)
    (abs_nonneg (Real.log (prefactor E a)))
  rw [mul_one] at hc1 hc2
  have hge := growth2_ge_one y
  have hnon : 0 ≤ growth2 y := le_trans zero_le_one hge
  have h0 := mul_nonneg (abs_nonneg (Real.log c)) hnon
  have h1 := mul_nonneg (abs_nonneg (Real.log (prefactor E a))) hnon
  have h2 := mul_nonneg (show 0 ≤ (1+R)^2/(2*a) by positivity) hnon
  rw [neg_div] at hLower
  apply abs_le.mpr
  dsimp only [A]
  constructor
  · nlinarith only [hLower, hRadius, hc1, neg_abs_le (Real.log c), hge, h1]
  · nlinarith only [hUpper, le_abs_self (Real.log (prefactor E a)), hc2, h0, h2, hge]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem normalized_second_le_growth (p : Measure E) [IsProbabilityMeasure p]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u ∈ Set.Icc a b, ∀ y, secondIntegral p u y / normalizer p u y ≤ C*growth2 y := by
  obtain ⟨R, hR, hM⟩ := exists_ballMass_pos p
  have hb := lt_of_lt_of_le ha hab
  let c := (2*b/a)*(1+R)^2+4*b/ballMass p R
  refine ⟨c, by dsimp only [c]; positivity, ?_⟩
  intro u hu y
  have h₁ := normalized_second_le_on_window p ha hu.1 hu.2 hR hM y
  have h₂ := mul_le_mul_of_nonneg_left (radius_square_le y hR)
    (show 0 ≤ 2*b/a by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (growth2_ge_one y)
    (show 0 ≤ 4*b/ballMass p R by positivity)
  exact h₁.trans (by dsimp only [c]; nlinarith only [h₂, h₃])

omit [FiniteDimensional ℝ E] in
theorem density_le_wider (p : Measure E) [IsProbabilityMeasure p]
    {a u b : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) (y : E) :
    density p u y ≤ (prefactor E a/prefactor E b)*density p b y := by
  have hu := lt_of_lt_of_le ha hau
  have hb := lt_of_lt_of_le hu hub
  have hz : normalizer p u y ≤ normalizer p b y :=
    integral_mono (integrable_weight' p hu y) (integrable_weight' p hb y)
      (weight_mono' hu hub y)
  have hzb : 0 ≤ normalizer p b y :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hc := prefactor_pos' (E:=E) hb
  have h := mul_le_mul (prefactor_anti' (E:=E) ha hau) hz
    (integral_nonneg (fun _ => (Real.exp_pos _).le)) (prefactor_pos' ha).le
  change density p u y ≤ _ at h
  refine h.trans_eq ?_
  unfold density
  field_simp [hc.ne']

private theorem density_hessian_log (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (y e : E) :
    fderiv ℝ (fderiv ℝ (density p u)) y e e =
      (density p u y) * ((fderiv ℝ (potential p u) y e)^2 -
        fderiv ℝ (fderiv ℝ (potential p u)) y e e) := by
  let F := density p u
  let U := potential p u
  have hF := (gaussian_density_contDiff_pos p hu).1
  have hPos := (gaussian_density_contDiff_pos p hu).2
  have hU : ContDiff ℝ 2 U := by
    change ContDiff ℝ 2 (fun x => -Real.log (F x))
    exact (hF.log (fun x => (hPos x).ne')).neg
  have he : F = fun x => Real.exp (-U x) := by
    funext x
    simp only [U, F, potential, neg_neg, Real.exp_log (hPos x)]
  have hd (x : E) : HasFDerivAt F ((-F x) • fderiv ℝ U x) x := by
    rw [he]
    simpa only [Pi.neg_apply, smul_neg, neg_smul] using
      (((hU.differentiable (by norm_num) x).hasFDerivAt).neg.exp)
  have hf : fderiv ℝ F = fun x => (-F x) • fderiv ℝ U x := funext fun x => (hd x).fderiv
  have hu' := (hU.fderiv_right (m:=1) (by norm_num)).differentiable_one y
  have h := ((hd y).neg.smul hu'.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => -F x • fderiv ℝ U x) y = _ at h
  change fderiv ℝ (fderiv ℝ F) y e e = _
  conv_lhs => rw [hf, h]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, neg_apply,
    smul_eq_mul, Pi.neg_apply, F]
  ring

private theorem posterior_moments (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (y : E) :
    let P := posterior p u y
    let U := potential p u
    IsProbabilityMeasure P ∧ MemLp (fun x : E => x) 2 P ∧
    (∀ e, fderiv ℝ U y e = inner ℝ (y-(∫ x, x ∂P)) e/u) ∧
    ∀ e f, fderiv ℝ (fderiv ℝ U) y e f =
      inner ℝ e f/u-covarianceBilin P e f/u^2 := by
  have hC : 0 < prefactor E u := prefactor_pos' hu
  have hU : potential p u = (fun y =>
      -Real.log (prefactor E u * ∫ x, Real.exp (-‖y-x‖^2/(2*u)) ∂p)) := by
    funext y
    unfold potential density normalizer weight
    simp_rw [norm_sub_rev y]
  rw [hU]
  have h := gaussian_convolution_derivatives p hu hC
  exact ⟨(h.1 y).1, (h.1 y).2, h.2.1 y, h.2.2 y⟩

private theorem posterior_shift_second {P : Measure E} [IsProbabilityMeasure P]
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
    have h := integral_inner (𝕜:=ℝ)
      ((hP.integrable (by norm_num)).sub (integrable_const y)) e
    change (∫ x, f x ∂P) = inner ℝ e (∫ x, x-y ∂P) at h
    rw [h, integral_sub (hP.integrable (by norm_num)) (integrable_const y),
      integral_const, probReal_univ, one_smul]
  rw [hCov, variance_eq_sub hfp]
  change (inner ℝ (y-(∫ x, x ∂P)) e)^2 + ((∫ x, (f x)^2 ∂P) - (∫ x, f x ∂P)^2) = _
  rw [hmean, real_inner_comm e (y-(∫ x, x ∂P)), inner_sub_right, inner_sub_right]
  dsimp only [f]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem posterior_norm_second (p : Measure E) (u : ℝ) (y : E) :
    (∫ x, ‖x-y‖^2 ∂(posterior p u y)) = secondIntegral p u y/normalizer p u y := by
  rw [posterior, secondIntegral, integral_tilted, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (weight u y x/normalizer p u y)*‖x-y‖^2 =
    weight u y x*‖x-y‖^2/normalizer p u y
  ring

private theorem posterior_inner_second_le (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) (he : ‖e‖ = 1) :
    (∫ x, (inner ℝ e (x-y))^2 ∂(posterior p u y)) ≤
      secondIntegral p u y/normalizer p u y := by
  obtain ⟨hP, hX, _⟩ := posterior_moments p hu y
  have hXY := hX.sub (memLp_const y)
  rw [← posterior_norm_second]
  refine integral_mono (hXY.const_inner e).integrable_sq
    ((memLp_two_iff_integrable_sq_norm hXY.aestronglyMeasurable).mp hXY) fun x => ?_
  rw [← sq_abs (inner ℝ e (x-y))]
  exact pow_le_pow_left₀ (abs_nonneg _) (by
    simpa only [he, one_mul, Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) e (x-y)) 2

private theorem potential_directional_sq_le (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) (he : ‖e‖ = 1) :
    (fderiv ℝ (potential p u) y e)^2 ≤
      (secondIntegral p u y/normalizer p u y)/u^2 := by
  obtain ⟨hP, hX, hD, _⟩ := posterior_moments p hu y
  rw [hD, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hI := posterior_inner_second_le p hu y e he
  have hh := posterior_shift_second hX y e
  rw [← hh] at hI
  exact (le_add_of_nonneg_right (covarianceBilin_self_nonneg _)).trans hI

private theorem density_spatial_first (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (y e : E) :
    fderiv ℝ (density p u) y e = -density p u y * fderiv ℝ (potential p u) y e := by
  have hd := (gaussian_density_contDiff_pos p hu).1.differentiable (by norm_num) y
  have hp := (gaussian_density_contDiff_pos p hu).2 y
  have h := (hd.hasFDerivAt.log hp.ne').neg
  change HasFDerivAt (potential p u) _ y at h
  rw [h.fderiv, neg_apply, smul_apply, smul_eq_mul]
  field_simp [hp.ne']

private theorem density_spatial_second (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (y e : E) (he : ‖e‖ = 1) :
    fderiv ℝ (fderiv ℝ (density p u)) y e e = density p u y *
      ((∫ z, (inner ℝ e (z-y))^2 ∂(posterior p u y))/u^2 - 1/u) := by
  obtain ⟨hP, hX, hD, hDD⟩ := posterior_moments p hu y
  rw [density_hessian_log p hu, hD, hDD, real_inner_self_eq_norm_sq, he, one_pow, div_pow,
    ← posterior_shift_second hX y e]
  ring

private theorem positive_ratio_spatial_second_le (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) (he : ‖e‖ = 1) :
    |fderiv ℝ (fderiv ℝ (density p u)) y e e| ≤ density p u y *
      ((secondIntegral p u y/normalizer p u y)/u^2 + 1/u) := by
  have hp := (gaussian_density_contDiff_pos p hu).2 y
  have hin : 0 ≤ ∫ z, (inner ℝ e (z-y))^2 ∂(posterior p u y) :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [density_spatial_second p hu y e he, abs_mul, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (div_nonneg hin (sq_nonneg _)), abs_of_pos (by positivity : 0 < 1/u)]
    exact add_le_add_left (div_le_div_of_nonneg_right (posterior_inner_second_le p hu y e he)
      (sq_nonneg _)) _)

/-- Finite second moment of the actual smoothed law, expressed as a
weighted volume integral of its Gaussian density. -/
theorem density_growth2_integrable (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (fun x : E => x) 2 p) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y => growth2 y * density p v y) (volume : Measure E) := by
  let G := stdGaussian E
  let f : E × E → E := fun z => z.1+Real.sqrt v • z.2
  have hg : MemLp (fun x : E => x) 2 G := IsGaussian.memLp_two_id
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hLp : MemLp f 2 (p.prod G) := (hp.comp_fst G).add ((hg.comp_snd p).const_smul _)
  have hMp : MemLp (fun x : E => x) 2 ((p.prod G).map f) :=
    (memLp_map_measure_iff continuous_id'.aestronglyMeasurable hf.aemeasurable).mpr hLp
  have hw := (memLp_two_iff_integrable_sq_norm hMp.aestronglyMeasurable).mp hMp
  change Integrable (fun y => ‖y‖^2)
    ((p.prod (stdGaussian E)).map (fun z => z.1+Real.sqrt v • z.2)) at hw
  rw [gaussian_observation_density p hv] at hw
  have hc := (gaussian_density_contDiff_pos p hv).1.continuous
  have hPos := (gaussian_density_contDiff_pos p hv).2
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (density p v y)) (volume : Measure E) :=
    hc.measurable.ennreal_ofReal.aemeasurable
  have hi := (integrable_withDensity_iff_integrable_smul₀' hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hw
  simp only [smul_eq_mul] at hi
  have hI : Integrable (fun y => (density p v y)*‖y‖^2) (volume : Measure E) := by
    convert hi using 1
    funext y
    rw [ENNReal.toReal_ofReal (hPos y).le]
  have bound := ((density_integrable_volume p hv).const_mul 2).add (hI.const_mul 2)
  have hcont : Continuous (fun y => growth2 y * density p v y) := by
    unfold growth2 growth1
    fun_prop
  refine bound.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ growth2 y from (sq_nonneg _)) (hPos y).le)]
  change growth2 y*density p v y ≤ 2*density p v y+ 2*(density p v y*‖y‖^2)
  have h : growth2 y ≤ 2+2*‖y‖^2 := by unfold growth2 growth1; nlinarith only [sq_nonneg (‖y‖-1)]
  nlinarith only [mul_le_mul_of_nonneg_right h (hPos y).le]

/-- Positive-time control of the raw and normalized heat operator, along
with the density and its logarithm. The envelope density uses variance
`2*b`, and normalized terms need only quadratic spatial growth. -/
theorem time_window_bounds (p : Measure E) [IsProbabilityMeasure p]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Set.Icc a b, ∀ y,
      density p u y ≤ C*density p (2*b) y ∧
      |Real.log (density p u y)| ≤ C*growth2 y ∧
      |(Δ (density p u)) y| ≤ C*density p (2*b) y ∧
      |(Δ (density p u)) y| ≤ C*growth2 y*density p u y := by
  obtain ⟨l, hl, lB⟩ := log_density_le_growth p ha hab
  obtain ⟨m, hm, mB⟩ := normalized_second_le_growth p ha hab
  have hb := lt_of_lt_of_le ha hab
  let d := (Module.finrank ℝ E : ℝ)
  let W := density p (2*b)
  let h := prefactor E a/prefactor E (2*b)
  let k := (4+d)/a*h
  let s := m/a^2 + d/a
  let C := 1+h+l+k+s
  have hh : 0 < h := div_pos (prefactor_pos' ha) (prefactor_pos' (by positivity))
  have hk : 0 < k := by dsimp only [k, d]; positivity
  have hs : 0 < s := by dsimp only [s, d]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun u hu y => ?_⟩
  have hup := lt_of_lt_of_le ha hu.1
  have hw := (gaussian_density_contDiff_pos p (show 0 < 2*b by positivity)).2 y
  have hP := (gaussian_density_contDiff_pos p hup).2 y
  have hG := growth2_ge_one y
  have hRaw := gaussian_heat_tangent_dominated p ha hu.1 hu.2 y
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)] at hRaw
  have hK : |(Δ (density p u)) y| ≤ k*W y := by
    change |(Δ (density p u)) y|/2 ≤ ((4+d)/(2*a)*h)*W y at hRaw
    have he : ((4+d)/(2*a)*h)*W y = k*W y/2 := by
      dsimp only [k]
      field_simp [ha.ne']
    rw [he] at hRaw
    linarith only [hRaw]
  have hub2 : u ≤ 2*b := hu.2.trans (by linarith only [hb])
  have hPmon := density_le_wider p ha hu.1 hub2 y
  have hZ : 0 < normalizer p u y := integral_exp_pos (integrable_weight' p hup y)
  have hT : 0 ≤ secondIntegral p u y/normalizer p u y :=
    div_nonneg (integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) hZ.le
  have hDlt : |(Δ (density p u)) y| ≤ s*growth2 y*density p u y := by
    have hExpr : (Δ (density p u)) y = density p u y *
        ((secondIntegral p u y/normalizer p u y)/u^2 - d/u) := by
      rw [laplacian_density p hup y]
      dsimp only [d, density]
      field_simp [hup.ne', hZ.ne']
    rw [hExpr, abs_mul, abs_of_nonneg hP.le, mul_comm (density p u y)]
    apply mul_le_mul_of_nonneg_right _ hP.le
    have h₂ : (secondIntegral p u y/normalizer p u y)/u^2 ≤ (m/a^2)*growth2 y := by
      rw [div_mul_eq_mul_div]
      exact ((div_le_div_of_nonneg_left hT (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hu.1 2))).trans
          (div_le_div_of_nonneg_right (mB u hu y) (sq_nonneg _))
    have h₃ : d/u ≤ (d/a)*growth2 y :=
      (div_le_div_of_nonneg_left (by dsimp only [d]; positivity) ha hu.1).trans
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hG (show 0 ≤ d/a by dsimp only [d]; positivity))
    have hAbs := abs_sub ((secondIntegral p u y/normalizer p u y)/u^2) (d/u)
    rw [abs_of_nonneg (div_nonneg hT (sq_nonneg _)),
      abs_of_nonneg (show 0 ≤ d/u by dsimp only [d]; positivity)] at hAbs
    exact hAbs.trans (by dsimp only [s]; rw [add_mul]; exact add_le_add h₂ h₃)
  refine ⟨hPmon.trans (mul_le_mul_of_nonneg_right (by change _ ≤ 1+h+l+k+s; linarith only [hl,hk,hs])
      hw.le), (lB u hu y).trans (mul_le_mul_of_nonneg_right
      (by change _ ≤ 1+h+l+k+s; linarith only [hh,hk,hs]) (le_trans zero_le_one hG)),
    hK.trans (mul_le_mul_of_nonneg_right (by change _ ≤ 1+h+l+k+s; linarith only [hh,hl,hs])
      hw.le), hDlt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by change _ ≤ 1+h+l+k+s; linarith only [hh,hl,hk]) (le_trans zero_le_one hG)) hP.le)⟩

/-- The actual two-density entropy integrand and its time derivative
admit the required positive-time L¹ control if the priors have finite
second moments. The normalized reference Laplacian is used only after
the algebraic cancellation of the likelihood-ratio denominator. -/
theorem relative_entropy_time_domain (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ u ∈ Set.Icc a b, Integrable (entropyDensity (density p u) (density q u)) volume) ∧
    ∃ bound : E → ℝ, Integrable bound volume ∧
      ∀ u ∈ Set.Icc a b, ∀ y,
        ‖entropyTangent (density p u) (density q u) y‖ ≤ bound y := by
  obtain ⟨A, hA, pB⟩ := time_window_bounds p ha hab
  obtain ⟨B, hB, qB⟩ := time_window_bounds q ha hab
  have hb := lt_of_lt_of_le ha hab
  have h2b : 0 < 2*b := by positivity
  let P := density p (2*b)
  let Q := density q (2*b)
  let F := fun y => growth2 y*P y
  let G := fun y => growth2 y*Q y
  have hF : Integrable F (volume : Measure E) := density_growth2_integrable p hp h2b
  have hG : Integrable G (volume : Measure E) := density_growth2_integrable q hq h2b
  have hFQ (y : E) : 0 ≤ P y := ((gaussian_density_contDiff_pos p h2b).2 y).le
  have hGQ (y : E) : 0 ≤ Q y := ((gaussian_density_contDiff_pos q h2b).2 y).le
  have hlogAbs (u : ℝ) (hu : u ∈ Set.Icc a b) (y : E) :
      |logRatio (density p u) (density q u) y| ≤ (A+B)*growth2 y := by
    unfold logRatio
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (pB u hu y).2.1 (qB u hu y).2.1)
  constructor
  · intro u hu
    have hu' := lt_of_lt_of_le ha hu.1
    obtain ⟨hpC, hpP⟩ := gaussian_density_contDiff_pos p hu'
    obtain ⟨hqC, hqP⟩ := gaussian_density_contDiff_pos q hu'
    have hc : Continuous (entropyDensity (density p u) (density q u)) := by
      unfold entropyDensity logRatio
      exact ((hpC.continuous.mul ((hpC.continuous.log (fun y => (hpP y).ne')).sub
        (hqC.continuous.log (fun y => (hqP y).ne')))).sub hpC.continuous).add hqC.continuous
    have hbound := (hF.const_mul (A*(A+B)+A)).add (hG.const_mul B)
    refine hbound.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, entropyDensity]
    have h := (abs_add_le (density p u y * logRatio (density p u) (density q u) y -
      density p u y) (density q u y)).trans
      (add_le_add_left (abs_sub _ _) _)
    rw [abs_mul, abs_of_pos (hpP y), abs_of_pos (hqP y)] at h
    have hR := growth2_ge_one y
    calc
      _ ≤ density p u y * |logRatio (density p u) (density q u) y| +
        density p u y + density q u y := h
      _ ≤ (A*P y)*((A+B)*growth2 y) + A*P y + B*Q y :=
        add_le_add
          (add_le_add (mul_le_mul (pB u hu y).1 (hlogAbs u hu y)
            (abs_nonneg _) (mul_nonneg hA.le (hFQ y))) (pB u hu y).1) (qB u hu y).1
      _ ≤ _ := by
        change _ ≤ (A*(A+B)+A)*(growth2 y*P y)+B*(growth2 y*Q y)
        have h1 := mul_le_mul_of_nonneg_left hR (mul_nonneg hA.le (hFQ y))
        have h2 := mul_le_mul_of_nonneg_left hR (mul_nonneg hB.le (hGQ y))
        nlinarith only [h1, h2]
  · let D := (A+B)*A + B + A*B
    refine ⟨fun y => D*(F y+G y), (hF.add hG).const_mul D, ?_⟩
    intro u hu y
    have hu' := lt_of_lt_of_le ha hu.1
    have hpP := (gaussian_density_contDiff_pos p hu').2 y
    have hqP := (gaussian_density_contDiff_pos q hu').2 y
    let f := density p u y
    let g := density q u y
    let L := logRatio (density p u) (density q u) y
    let X := (Δ (density p u)) y
    let Y := (Δ (density q u)) y
    have hR := growth2_ge_one y
    have hf : 0 < f := hpP
    have hg : 0 < g := hqP
    change ‖(L*X+(1-f/g)*Y)/2‖ ≤ _
    have hy : (f/g)*|Y| ≤ (A*B)*F y := by
      have h1 := mul_le_mul_of_nonneg_left (qB u hu y).2.2.2 (div_pos hf hg).le
      have h2 : f/g*(B*growth2 y*g) = f*(B*growth2 y) := by field_simp [hg.ne']
      change _ ≤ f/g*(B*growth2 y*g) at h1
      rw [h2] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (pB u hu y).1
        (mul_nonneg hB.le (le_trans zero_le_one hR))).trans_eq (by dsimp only [F]; ring))
    have hz : |(1-f/g)*Y| ≤ B*Q y+(A*B)*F y := by
      rw [sub_mul, one_mul]
      exact (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_pos (div_pos hf hg)]
        exact add_le_add (qB u hu y).2.2.1 hy)
    have hLX : |L*X| ≤ (A+B)*A*F y := by
      rw [abs_mul]
      exact (mul_le_mul (hlogAbs u hu y) (pB u hu y).2.2.1 (abs_nonneg _)
        (mul_nonneg (by positivity) (le_trans zero_le_one hR))).trans_eq
          (by dsimp only [F]; ring)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
    have hTotal : |L*X+(1-f/g)*Y| ≤ D*(F y+G y) := by
      apply (abs_add_le _ _).trans
      apply (add_le_add hLX hz).trans
      dsimp only [D, F, G]
      have h1 := mul_le_mul_of_nonneg_left hR (mul_nonneg hB.le (hGQ y))
      have hFx : 0 ≤ growth2 y*P y := mul_nonneg (le_trans zero_le_one hR) (hFQ y)
      have hGx : 0 ≤ growth2 y*Q y := mul_nonneg (le_trans zero_le_one hR) (hGQ y)
      nlinarith only [h1, mul_nonneg hB.le hFx, mul_nonneg (mul_pos hA hB).le hGx,
        mul_nonneg (mul_pos (add_pos hA hB) hA).le hGx]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hTotal

/-- On a positive variance window, each unit-direction density
derivative has a wider-variance envelope, while its log derivative and
normalized second derivative grow linearly and quadratically. -/
theorem spatial_window_bounds (p : Measure E) [IsProbabilityMeasure p]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Set.Icc a b, ∀ y e, ‖e‖ = 1 →
      |fderiv ℝ (potential p u) y e| ≤ C*growth1 y ∧
      |fderiv ℝ (density p u) y e| ≤ C*density p (2*b) y ∧
      |fderiv ℝ (fderiv ℝ (density p u)) y e e| ≤ C*density p (2*b) y ∧
      |fderiv ℝ (density p u) y e| ≤ C*growth1 y*density p u y ∧
      |fderiv ℝ (fderiv ℝ (density p u)) y e e| ≤ C*growth2 y*density p u y := by
  obtain ⟨A, hA, hAdata⟩ := time_window_bounds p ha hab
  obtain ⟨M, hM, hMdata⟩ := normalized_second_le_growth p ha hab
  have hb := lt_of_lt_of_le ha hab
  let d := (Module.finrank ℝ E : ℝ)
  let K := A+(d/a)*A
  let L := Real.sqrt (M/a^2)
  let J := M/a^2+1/a
  let C := 1+L+(A+K)+(K+A/a)+J
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun u hu y e he => ?_⟩
  have hup := lt_of_lt_of_le ha hu.1
  let f := density p u y
  let W := density p (2*b) y
  have hf : 0 < f := (gaussian_density_contDiff_pos p hup).2 y
  have hW : 0 < W := (gaussian_density_contDiff_pos p (by positivity : 0 < 2*b)).2 y
  obtain ⟨hfBound, _, hDelta, _⟩ := hAdata u hu y
  have hZ : 0 < normalizer p u y := integral_exp_pos (integrable_weight' p hup y)
  let S := (secondIntegral p u y / normalizer p u y) / u^2
  have hS : 0 ≤ S := div_nonneg
    (div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ.le)
    (sq_nonneg _)
  have hSG : S ≤ (M/a^2)*growth2 y := by
    rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right (hMdata u hu y) (sq_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg hM.le
      (le_trans zero_le_one (growth2_ge_one y))) (sq_pos_of_pos ha)
      (pow_le_pow_left₀ ha.le hu.1 2)
  have hG : f*S ≤ K*W := by
    have heq : f*S = (Δ (density p u)) y + (d/u)*f := by
      rw [laplacian_density p hup y]
      dsimp only [f, S, d, density]
      field_simp [hZ.ne', hup.ne']
      ring
    rw [heq]
    have h :=
      mul_le_mul (div_le_div_of_nonneg_left hd ha hu.1) hfBound hf.le (div_nonneg hd ha.le)
    change d/u*f ≤ (d/a)*(A*W) at h
    calc
      _ ≤ A*W + (d/a)*(A*W) := add_le_add ((le_abs_self _).trans hDelta) h
      _ = _ := by dsimp only [K]; ring
  let z := abs (fderiv ℝ (potential p u) y e)
  have hzS : z^2 ≤ S := by dsimp only [z]; rw [sq_abs]; exact potential_directional_sq_le p hup y e he
  have hg1 := growth1_ge_one y
  have hGL : z ≤ L*growth1 y := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL.le (le_trans zero_le_one hg1))).mp
    rw [mul_pow, show L^2 = M/a^2 from Real.sq_sqrt (by positivity)]
    exact hzS.trans hSG
  have hN1 : |fderiv ℝ (density p u) y e| = f*z := by
    rw [density_spatial_first p hup, abs_mul, abs_neg, abs_of_pos hf]
  have hN2 := positive_ratio_spatial_second_le p hup y e he
  change _ ≤ f*(S+1/u) at hN2
  have hRaw1 : |fderiv ℝ (density p u) y e| ≤ (A+K)*W := by
    rw [hN1, add_mul]
    have hz1 : z ≤ 1+S := by nlinarith only [hzS, sq_nonneg (z-1/2)]
    exact (mul_le_mul_of_nonneg_left hz1 hf.le).trans
      (by rw [mul_add, mul_one]; exact add_le_add hfBound hG)
  have hRaw2 : |fderiv ℝ (fderiv ℝ (density p u)) y e e| ≤ (K+A/a)*W := by
    apply hN2.trans
    rw [mul_add, add_mul]
    apply add_le_add hG
    calc
      f*(1/u) ≤ (A*W)*(1/a) :=
        mul_le_mul hfBound (div_le_div_of_nonneg_left (by norm_num) ha hu.1)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hNorm2 : |fderiv ℝ (fderiv ℝ (density p u)) y e e| ≤ J*growth2 y*f := by
    apply hN2.trans
    rw [mul_comm f]
    apply mul_le_mul_of_nonneg_right _ hf.le
    dsimp only [J]
    rw [add_mul]
    apply add_le_add hSG
    exact (div_le_div_of_nonneg_left (by norm_num) ha hu.1).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (growth2_ge_one y)
        (show 0 ≤ 1/a by positivity))
  have hCL : L ≤ C := by dsimp only [C]; linarith only [hA, hK, hJ, div_pos hA ha]
  have hC1 : A+K ≤ C := by dsimp only [C]; linarith only [hK,hJ,hL,div_pos hA ha]
  have hC2 : K+A/a ≤ C := by dsimp only [C]; linarith only [hA,hK,hJ,hL]
  have hCJ : J ≤ C := by dsimp only [C]; linarith only [hA,hK,hL,div_pos hA ha]
  have hLC := hGL.trans (mul_le_mul_of_nonneg_right hCL (le_trans zero_le_one hg1))
  refine ⟨hLC, hRaw1.trans (mul_le_mul_of_nonneg_right hC1 hW.le),
    hRaw2.trans (mul_le_mul_of_nonneg_right hC2 hW.le), ?_,
    hNorm2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCJ (le_trans zero_le_one (growth2_ge_one y))) hf.le)⟩
  rw [hN1, mul_comm f]
  exact mul_le_mul_of_nonneg_right hLC hf.le

private theorem potential_contDiff' (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) : ContDiff ℝ 2 (potential p u) := by
  obtain ⟨hf, hp⟩ := gaussian_density_contDiff_pos p hu
  change ContDiff ℝ 2 (fun y => -Real.log (density p u y))
  exact (hf.log fun y => (hp y).ne').neg

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem logRatio_eq_potential_sub (p q : Measure E) (u : ℝ) :
    logRatio (density p u) (density q u) = fun y => potential q u y - potential p u y := by
  funext y
  simp only [logRatio, potential]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_directional {f : E → ℝ} (hf : ContDiff ℝ 1 f) (e : E) :
    Continuous (directional f e) :=
  (hf.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_directional {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e : E) :
    ContDiff ℝ 1 (directional f e) :=
  (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hf.fderiv_right (m:=1) (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_second_eq {f : E → ℝ} (hf : ContDiff ℝ 2 f) (e y : E) :
    directional (directional f e) e y = fderiv ℝ (fderiv ℝ f) y e e := by
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiable_one y
  have h := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp y hd.hasFDerivAt
  change HasFDerivAt (directional f e) _ y at h
  exact congrFun (congrArg DFunLike.coe h.fderiv) e

private theorem integrable_of_abs_bound {f g : E → ℝ}
    (hf : Continuous f) (hg : Integrable g (volume : Measure E))
    (h : ∀ x, |f x| ≤ g x) : Integrable f volume :=
  hg.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact h x))

/-- All six directional spatial IBP products in relative de Bruijn are
integrable for the actual Gaussian densities, with finite second moments
of the priors. No compact support of the log or ratio test is needed. -/
theorem gaussian_relative_spatial_domain (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    {u : ℝ} (hu : 0 < u) (e : E) (he : ‖e‖ = 1) :
    DirectionDomain (volume : Measure E) (logRatio (density p u) (density q u)) (density p u) e ∧
    DirectionDomain (volume : Measure E) (oneMinusRatio (density p u) (density q u)) (density q u) e := by
  let f := density p u
  let g := density q u
  let ℓ := logRatio f g
  let r := oneMinusRatio f g
  let W := density p (2*u)
  let V := density q (2*u)
  let F := fun y => growth2 y*W y
  let G := fun y => growth2 y*V y
  have h2u : 0 < 2*u := by positivity
  have hF : Integrable F (volume : Measure E) := density_growth2_integrable p hp h2u
  have hG : Integrable G (volume : Measure E) := density_growth2_integrable q hq h2u
  have hV : Integrable V (volume : Measure E) := density_integrable_volume q h2u
  have hWnon y : 0 ≤ W y := ((gaussian_density_contDiff_pos p h2u).2 y).le
  have hVnon y : 0 ≤ V y := ((gaussian_density_contDiff_pos q h2u).2 y).le
  obtain ⟨hfC, hfP⟩ := gaussian_density_contDiff_pos p hu
  obtain ⟨hgC, hgP⟩ := gaussian_density_contDiff_pos q hu
  obtain ⟨A, hA, hAp⟩ := spatial_window_bounds p hu (le_refl u)
  obtain ⟨B, hB, hBp⟩ := spatial_window_bounds q hu (le_refl u)
  obtain ⟨J, hJ, hJp⟩ := time_window_bounds p hu (le_refl u)
  obtain ⟨K, hK, hKp⟩ := log_density_le_growth q hu (le_refl u)
  have hmem : u ∈ Set.Icc u u := ⟨le_refl u, le_refl u⟩
  have hUq := potential_contDiff' q hu
  have hUp := potential_contDiff' p hu
  have hℓ : ContDiff ℝ 2 ℓ := by
    change ContDiff ℝ 2 (logRatio (density p u) (density q u))
    rw [logRatio_eq_potential_sub]
    exact hUq.sub hUp
  have hR : r = fun y => 1-Real.exp (ℓ y) := by
    funext y
    simp only [r, ℓ, oneMinusRatio, logRatio, Real.exp_sub]
    rw [Real.exp_log (show 0 < f y from hfP y), Real.exp_log (show 0 < g y from hgP y)]
  have hr : ContDiff ℝ 2 r := hR.symm ▸ (contDiff_const.sub hℓ.exp)
  have hDℓ y : |directional ℓ e y| ≤ (A+B)*growth1 y := by
    change |(fderiv ℝ (logRatio (density p u) (density q u)) y) e| ≤ _
    rw [logRatio_eq_potential_sub]
    have hD := (((hUq.differentiable (by norm_num) y).hasFDerivAt).sub
      ((hUp.differentiable (by norm_num) y).hasFDerivAt)).fderiv
    change fderiv ℝ (fun x => potential q u x - potential p u x) y = _ at hD
    rw [hD, sub_apply, add_mul]
    exact (abs_sub _ _).trans (by
      simpa only [add_comm] using add_le_add ((hBp u hmem y e he).1) ((hAp u hmem y e he).1))
  have hDr y : directional r e y = -(f y/g y)*directional ℓ e y := by
    have h := (hasFDerivAt_const (1 : ℝ) y).sub
      (((hℓ.differentiable (by norm_num) y).hasFDerivAt).exp)
    change HasFDerivAt (fun y => 1-Real.exp (ℓ y)) _ y at h
    rw [directional, hR, h.fderiv]
    have hexp : Real.exp (ℓ y) = f y/g y := by
      simp only [ℓ, logRatio, Real.exp_sub, Real.exp_log (hfP y), Real.exp_log (hgP y), f, g]
    simp only [zero_sub, neg_apply, smul_apply, smul_eq_mul, hexp, directional]
    ring
  have hLog y : |ℓ y| ≤ (J+K)*growth2 y := by
    change |Real.log (density p u y)-Real.log (density q u y)| ≤ _
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hJp u hmem y).2.1 (hKp u hmem y))
  have hf1 y : |directional f e y| ≤ A*W y := (hAp u hmem y e he).2.1
  have hf2 y : |directional (directional f e) e y| ≤ A*W y := by
    rw [directional_second_eq hfC]
    exact (hAp u hmem y e he).2.2.1
  have hg1 y : |directional g e y| ≤ B*V y := (hBp u hmem y e he).2.1
  have hg2 y : |directional (directional g e) e y| ≤ B*V y := by
    rw [directional_second_eq hgC]
    exact (hBp u hmem y e he).2.2.1
  have hgn1 y : |directional g e y| ≤ B*growth1 y*g y := (hBp u hmem y e he).2.2.2.1
  have hgn2 y : |directional (directional g e) e y| ≤ B*growth2 y*g y := by
    rw [directional_second_eq hgC]
    exact (hBp u hmem y e he).2.2.2.2
  have hFP y : f y ≤ J*W y := (hJp u hmem y).1
  have Hfg y : 0 < f y/g y := div_pos (hfP y) (hgP y)
  have hfgGap y :
      (f y/g y)*(B*growth2 y*g y) ≤ (B*J)*F y := by
    have h : (f y/g y)*(B*growth2 y*g y) = f y*(B*growth2 y) := by
      calc
        _ = f y*(B*growth2 y)*(g y/g y) := by ring
        _ = _ := by rw [div_self (show g y ≠ 0 from (hgP y).ne'), mul_one]
    rw [h]
    exact (mul_le_mul_of_nonneg_right (hFP y) (mul_nonneg hB.le
      (le_trans zero_le_one (growth2_ge_one y)))).trans_eq (by dsimp only [F]; ring)
  have hbP {k : E → ℝ} (hk : Continuous k) (hk' : ∀ y, |k y| ≤ A*W y) :
      Integrable (fun y => ℓ y*k y) volume := by
    refine integrable_of_abs_bound (hℓ.continuous.mul hk)
      (hF.const_mul ((J+K)*A)) fun y => ?_
    rw [abs_mul]
    exact (mul_le_mul (hLog y) (hk' y) (abs_nonneg _)
      (mul_nonneg (by positivity) (le_trans zero_le_one (growth2_ge_one y)))).trans_eq
        (by dsimp only [F]; ring)
  have hbQ {k : E → ℝ} (hk : Continuous k) (hk' : ∀ y, |k y| ≤ B*V y)
      (hkn : ∀ y, |k y| ≤ B*growth2 y*g y) :
      Integrable (fun y => r y*k y) volume := by
    refine integrable_of_abs_bound (hr.continuous.mul hk)
      ((hV.const_mul B).add (hF.const_mul (B*J))) fun y => ?_
    change |(1-f y/g y)*k y| ≤ B*V y + (B*J)*F y
    rw [sub_mul, one_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (Hfg y)]
    exact add_le_add (hk' y) ((mul_le_mul_of_nonneg_left (hkn y) (Hfg y).le).trans
      (hfgGap y))
  have hf1C := continuous_directional (hfC.of_le (by norm_num)) e
  have hf2C := continuous_directional (contDiff_directional hfC e) e
  have hg1C := continuous_directional (hgC.of_le (by norm_num)) e
  have hg2C := continuous_directional (contDiff_directional hgC e) e
  refine ⟨⟨?_, hbP hf2C hf2, hbP hf1C hf1⟩, ⟨?_, hbQ hg2C hg2 hgn2,
    hbQ hg1C hg1 (fun y => (hgn1 y).trans ?_)⟩⟩
  · refine integrable_of_abs_bound
      ((continuous_directional (hℓ.of_le (by norm_num)) e).mul hf1C)
      (hF.const_mul ((A+B)*A)) fun y => ?_
    rw [abs_mul]
    refine (mul_le_mul
      ((hDℓ y).trans (mul_le_mul_of_nonneg_left (growth1_le_growth2 y) (by positivity)))
      (hf1 y) (abs_nonneg _)
      (mul_nonneg (by positivity) (le_trans zero_le_one (growth2_ge_one y)))).trans_eq ?_
    dsimp only [F]
    ring
  · refine integrable_of_abs_bound
      ((continuous_directional (hr.of_le (by norm_num)) e).mul hg1C)
      (hF.const_mul (((A+B)*B)*J)) fun y => ?_
    rw [hDr, abs_mul, abs_mul, abs_neg, abs_of_pos (Hfg y)]
    have h : (f y/g y*((A+B)*growth1 y))*(B*growth1 y*g y) =
        ((A+B)*B)*growth2 y*f y := by
      calc
        _ = ((A+B)*B)*growth2 y*f y*(g y/g y) := by unfold growth2; ring
        _ = _ := by rw [div_self (show g y ≠ 0 from (hgP y).ne'), mul_one]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left (hDℓ y) (Hfg y).le)
        (hgn1 y) (abs_nonneg _) (mul_nonneg (Hfg y).le
          (mul_nonneg (add_nonneg hA.le hB.le) (le_trans zero_le_one (growth1_ge_one y))))).trans_eq h).trans
      ((mul_le_mul_of_nonneg_left (hFP y) (mul_nonneg (mul_nonneg (add_nonneg hA.le hB.le) hB.le)
          (show 0 ≤ growth2 y from sq_nonneg _))).trans_eq
        (by dsimp only [F]; ring))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (growth1_le_growth2 y) hB.le) (hgP y).le

/-- The true law after adding independent centered Gaussian noise
with variance `u`. -/
def heatLaw (p : Measure E) (u : ℝ) : Measure E :=
  (p.prod (stdGaussian E)).map (fun x => x.1 + Real.sqrt u • x.2)

theorem heatLaw_eq_densityLaw (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) :
    heatLaw p u = densityLaw volume (density p u) :=
  gaussian_observation_density p hu

/-- Genuine finite relative KL and the exact relative de Bruijn identity
at all strictly positive heat times. No input relative entropy, initial
density or regularity hypothesis is needed; finite second moments of
both probability priors suffice. No claim is made about the endpoint
`u=0`. -/
theorem gaussian_relative_deBruijn (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp (fun x : E => x) 2 p)
    (hq : MemLp (fun x : E => x) 2 q) {v : ℝ} (hv : 0 < v) :
    klDiv (heatLaw p v) (heatLaw q v) ≠ ⊤ ∧
      Integrable (fisherDensity (density p v) (density q v)) volume ∧
      HasDerivAt (fun u => (klDiv (heatLaw p u) (heatLaw q u)).toReal)
        (-(∫ y, fisherDensity (density p v) (density q v) y)/2) v := by
  let a := v/2
  let b := 2*v
  let s := Set.Ioo a b
  let e := stdOrthonormalBasis ℝ E
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a,b]; linarith
  have hvs : v ∈ s := by
    change v/2 < v ∧ v < 2*v
    constructor <;> linarith
  have hs : s ∈ 𝓝 v := isOpen_Ioo.mem_nhds hvs
  have hIcc : s ⊆ Set.Icc a b := fun _ h => ⟨h.1.le,h.2.le⟩
  have hup (u : ℝ) (hu : u ∈ s) : 0 < u := lt_trans ha hu.1
  obtain ⟨hInt, B, hB, hdom⟩ := relative_entropy_time_domain p q hp hq ha hab
  have hP u (hu : u ∈ s) := gaussian_density_contDiff_pos p (hup u hu)
  have hQ u (hu : u ∈ s) := gaussian_density_contDiff_pos q (hup u hu)
  have h0 := hInt v (hIcc hvs)
  have hDP (i : Fin (Module.finrank ℝ E)) :=
    (gaussian_relative_spatial_domain p q hp hq hv (e i) (e.orthonormal.norm_eq_one i)).1
  have hDQ (i : Fin (Module.finrank ℝ E)) :=
    (gaussian_relative_spatial_domain p q hp hq hv (e i) (e.orthonormal.norm_eq_one i)).2
  have hBD : ∀ᵐ x ∂(volume : Measure E), ∀ u ∈ s,
      ‖entropyTangent (density p u) (density q u) x‖ ≤ B x :=
    Filter.Eventually.of_forall (fun x u hu => hdom u (hIcc hu) x)
  obtain ⟨hF, hDeriv⟩ := relative_deBruijn_kl e (volume : Measure E) (density p) (density q) hs
    (fun u hu => (hP u hu).1) (fun u hu => (hQ u hu).1)
    (fun u hu => (hP u hu).2) (fun u hu => (hQ u hu).2)
    (fun u hu => density_integrable_volume p (hup u hu))
    (fun u hu => density_integrable_volume q (hup u hu))
    (fun u hu y => gaussian_density_heat_PDE p (hup u hu) y)
    (fun u hu y => gaussian_density_heat_PDE q (hup u hu) y) h0 hB hBD hDP hDQ
  have hFin : klDiv (heatLaw p v) (heatLaw q v) ≠ ⊤ := by
    rw [heatLaw_eq_densityLaw p hv, heatLaw_eq_densityLaw q hv]
    exact klDiv_densityLaw_finite volume _ _ (hP v hvs).1.continuous (hQ v hvs).1.continuous
      (hP v hvs).2 (hQ v hvs).2 (density_integrable_volume p hv) (density_integrable_volume q hv) h0
  refine ⟨hFin, hF, hDeriv.congr_of_eventuallyEq ?_⟩
  exact Filter.mem_of_superset hs (fun u hu => by
    change (klDiv (heatLaw p u) (heatLaw q u)).toReal = _
    rw [heatLaw_eq_densityLaw p (hup u hu), heatLaw_eq_densityLaw q (hup u hu)])

/-- The Fisher term is the score's squared norm under the actual observation law. -/
theorem fisherDensity_integral_eq_heatLaw (p q : Measure E)
    [IsProbabilityMeasure p] {v : ℝ} (hv : 0 < v) :
    (∫ y, fisherDensity (density p v) (density q v) y ∂(volume : Measure E)) =
      ∫ y, ‖fderiv ℝ (logRatio (density p v) (density q v)) y‖^2 ∂(heatLaw p v) := by
  obtain ⟨hC, hP⟩ := gaussian_density_contDiff_pos p hv
  have hmeas : Measurable (fun y => ENNReal.ofReal (density p v y)) :=
    hC.continuous.measurable.ennreal_ofReal
  rw [heatLaw_eq_densityLaw p hv, densityLaw, integral_withDensity_eq_integral_toReal_smul
    hmeas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simp only [fisherDensity, ENNReal.toReal_ofReal (hP y).le, smul_eq_mul])

/-- Relative de Bruijn in the law/score form used in v13, at any strictly
positive variance. The prior laws are arbitrary probabilities with
finite second moments, and the divergence is the actual canonical KL. -/
theorem gaussian_relative_deBruijn_law (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp (fun x : E => x) 2 p)
    (hq : MemLp (fun x : E => x) 2 q) {v : ℝ} (hv : 0 < v) :
    klDiv (heatLaw p v) (heatLaw q v) ≠ ⊤ ∧
      HasDerivAt (fun u => (klDiv (heatLaw p u) (heatLaw q u)).toReal)
        (-(∫ y, ‖fderiv ℝ (logRatio (density p v) (density q v)) y‖^2
          ∂(heatLaw p v))/2) v := by
  obtain ⟨hfin, _, hd⟩ := gaussian_relative_deBruijn p q hp hq hv
  rw [fisherDensity_integral_eq_heatLaw p q hv] at hd
  exact ⟨hfin, hd⟩

end
end ColdStartV13.HeatTail
