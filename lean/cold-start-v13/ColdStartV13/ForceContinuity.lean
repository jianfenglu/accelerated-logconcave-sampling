import ColdStartV13.GainPath

/-!
# Joint continuity of actual posterior forces

The radius-center continuity needed for the real gain vector field follows
directly by dominated convergence. Gaussian damping supplies local domination
even if the input prior has no moments. This is not an existence theorem for
the nonlinear flow and does not identify its transported marginals.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianPosterior
open ColdStartV13.ForceMixing ColdStartV13.GainPath
open scoped NNReal ENNReal

namespace ColdStartV13.ForceContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_le_one (r : ℝ) (y a : E) : weight r y a ≤ 1 := by
  unfold weight
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sq_distance_mul_weight_le {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (y a : E) :
    ‖a-y‖^2 * weight r y a ≤ 2*R^2 := by
  let u := ‖a-y‖^2/(2*r^2)
  have h₁ := Real.mul_exp_neg_le_exp_neg_one u
  have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hi := mul_le_mul_of_nonneg_left (h₁.trans h₂) (show 0 ≤ 2*r^2 by positivity)
  unfold weight
  have he : 2*r^2*u = ‖a-y‖^2 := by unfold u; field_simp
  rw [neg_div]
  change ‖a-y‖^2 * Real.exp (-u) ≤ _
  rw [← he, mul_assoc]
  exact hi.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+r by linarith)])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_pos_mul_weight_le {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (y a : E) :
    ‖a-y‖ * weight r y a ≤ 1+2*R^2 := by
  have hx : ‖a-y‖ ≤ 1+‖a-y‖^2 := by nlinarith [sq_nonneg (‖a-y‖-1)]
  have h0 : 0 ≤ weight r y a := Real.exp_nonneg _
  calc
    _ ≤ (1+‖a-y‖^2)*weight r y a := mul_le_mul_of_nonneg_right hx h0
    _ = weight r y a + ‖a-y‖^2*weight r y a := by ring
    _ ≤ _ := add_le_add (weight_le_one r y a) (sq_distance_mul_weight_le hr hR y a)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem normalizer_positive (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (y : E) :
    0 < normalizer μ r y := by
  have h : Continuous (weight r y) := by unfold weight; fun_prop
  have hi : Integrable (weight r y) μ := Integrable.of_bound h.stronglyMeasurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight _ _ _ from Real.exp_nonneg _)]
      exact weight_le_one r y a)
  exact integral_exp_pos hi

section Marks

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Posterior expectation of a globally Lipschitz mark is jointly continuous
at every positive radius and center. No moment assumption on the prior is
imposed (only that it is a probability measure). -/
theorem posterior_mark_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → V) {L : ℝ≥0} (hL : LipschitzWith L f) (p : ℝ×E) (hr : 0 < p.1) :
    ContinuousAt (fun w : ℝ×E => ∫ a, f a ∂posterior μ w.1 w.2) p := by
  let W := fun w : ℝ×E => fun a : E => weight w.1 w.2 a
  let n := fun w => ∫ a, W w a ∂μ
  let N := fun w => ∫ a, W w a • f a ∂μ
  have hW (w : ℝ×E) : Continuous (W w) := by unfold W weight; fun_prop
  have hWa (a : E) : ContinuousAt (fun w : ℝ×E => W w a) p := by
    unfold W weight
    have hden : 2*p.1^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne')
    have hcD : Continuous (fun w : ℝ×E => 2*w.1^2) := by fun_prop
    have hcN : Continuous (fun w : ℝ×E => -‖a-w.2‖^2) := by fun_prop
    exact Real.continuous_exp.continuousAt.comp (hcN.continuousAt.div hcD.continuousAt hden)
  have hn : ContinuousAt n p :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Filter.Eventually.of_forall fun w => (hW w).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => Filter.Eventually.of_forall fun a => by
        change ‖weight w.1 w.2 a‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight _ _ _ from Real.exp_nonneg _)]
        exact weight_le_one w.1 w.2 a)
      (integrable_const _) (Filter.Eventually.of_forall hWa)
  let R : ℝ := p.1+1
  let Y : ℝ := ‖p.2‖+1
  let C : ℝ := (L:ℝ)*(1+2*R^2+Y)+‖f 0‖
  have hloc : ∀ᶠ w : ℝ×E in nhds p, 0 < w.1 ∧ w.1 < R ∧ ‖w.2‖ < Y :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hr).and
      ((continuous_fst.continuousAt.eventually_lt continuousAt_const (by dsimp [R]; linarith)).and
       ((continuous_snd.norm).continuousAt.eventually_lt continuousAt_const (by dsimp [Y]; linarith)))
  have hB : ∀ᶠ w : ℝ×E in nhds p, ∀ᵐ a ∂μ, ‖W w a • f a‖ ≤ C := by
    filter_upwards [hloc] with w hw
    filter_upwards with a
    let U := weight w.1 w.2 a
    have h0 : 0 ≤ U := Real.exp_nonneg _
    have h1 : U ≤ 1 := weight_le_one w.1 w.2 a
    have hf (a : E) : ‖f a‖ ≤ (L:ℝ)*‖a‖ + ‖f 0‖ := by
      have hh := hL.norm_sub_le a 0
      rw [sub_zero] at hh
      exact (norm_le_norm_sub_add (f a) (f 0)).trans (add_le_add hh le_rfl)
    have ha : ‖a‖ ≤ ‖a-w.2‖+‖w.2‖ := norm_le_norm_sub_add a w.2
    have hf' : ‖f a‖ ≤ (L:ℝ)*(‖a-w.2‖+‖w.2‖)+‖f 0‖ :=
      (hf a).trans (add_le_add (mul_le_mul_of_nonneg_left ha L.coe_nonneg) le_rfl)
    have h2 : ‖a-w.2‖*U ≤ 1+2*R^2 := norm_pos_mul_weight_le hw.1 hw.2.1.le w.2 a
    have h3 : ‖w.2‖*U ≤ Y :=
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (by simpa using hw.2.2.le)
    change ‖U • f a‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg h0]
    apply (mul_le_mul_of_nonneg_left hf' h0).trans
    unfold C
    calc
      _ = (L:ℝ)*(‖a-w.2‖*U + ‖w.2‖*U) + ‖f 0‖*U := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add h2 h3) L.coe_nonneg)
        ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_one _))
  have hN : ContinuousAt N p :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall fun w =>
        ((hW w).smul hL.continuous).stronglyMeasurable.aestronglyMeasurable)
      hB (integrable_const _)
      (Filter.Eventually.of_forall fun a => (hWa a).smul continuousAt_const)
  have hnPos : 0 < n p := normalizer_positive μ p.1 p.2
  have hEq (w : ℝ×E) : (∫ a, f a ∂posterior μ w.1 w.2) = (n w)⁻¹ • N w := by
    rw [posterior, integral_tilted]
    unfold n N W
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with a
    unfold weight
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [show (fun w : ℝ×E => ∫ a, f a ∂posterior μ w.1 w.2) = n⁻¹ • N from funext hEq]
  exact (hn.inv₀ hnPos.ne').smul hN

theorem meanForce_continuousAt_radius_center (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient F)) (p : ℝ×E) (hr : 0 < p.1) :
    ContinuousAt (fun w : ℝ×E => meanForce μ F w.1 w.2) p :=
  posterior_mark_continuousAt μ (gradient F) hL p hr

end Marks


section GainField

/-- Joint continuity of the actual observed force with respect to gain and
observation. The gain can be zero; only a positive base radius and interior
gain are required. -/
theorem pairForce_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    {r : ℝ} (hr : 0 < r) (x : E) (p : Gain×(E×E)) (hp : p.1 ∈ disk) :
    ContinuousAt (fun w : Gain×(E×E) => pairForce μ F r x w.1 w.2) p := by
  let b := fun w : Gain × (E×E) =>
    (r * radius w.1, x+r • (w.1.1 • w.2.1 + w.1.2 • w.2.2))
  have hb : Continuous b := by unfold b radius; fun_prop
  have hrad : 0 < (b p).1 := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hp))
  exact (meanForce_continuousAt_radius_center μ hL (b p) hrad).comp hb.continuousAt

/-- The actual right-hand side of the gain ODE is jointly continuous in
(time, observed rows) for a C¹ gain path at every interior gain. This
discharges the time/space-continuity premise of local ODE existence. -/
theorem gainField_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    {r : ℝ} (hr : 0 < r) (x : E) (G : ℝ → Gain) (hG : ContDiff ℝ 1 G)
    (p : ℝ×(E×E)) (hp : G p.1 ∈ disk) :
    ContinuousAt (fun w : ℝ×(E×E) =>
      ((deriv G w.1).1 • (-r • pairForce μ F r x (G w.1) w.2),
       (deriv G w.1).2 • (-r • pairForce μ F r x (G w.1) w.2))) p := by
  let B := fun w : ℝ×(E×E) => (G w.1,w.2)
  have hB : Continuous B := (hG.continuous.comp continuous_fst).prodMk continuous_snd
  have hQ := (pairForce_continuousAt μ hL hr x (B p) hp).comp hB.continuousAt
  have hD : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  have hDr : Continuous (fun w : ℝ×(E×E) => deriv G w.1) := hD.comp continuous_fst
  have h₁ : Continuous (fun w : ℝ×(E×E) => (deriv G w.1).1) := continuous_fst.comp hDr
  have h₂ : Continuous (fun w : ℝ×(E×E) => (deriv G w.1).2) := continuous_snd.comp hDr
  exact (h₁.continuousAt.smul (hQ.const_smul (-r))).prodMk
    (h₂.continuousAt.smul (hQ.const_smul (-r)))

end GainField

end ColdStartV13.ForceContinuity
