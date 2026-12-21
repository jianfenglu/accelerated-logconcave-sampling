import ColdStartV13.SourceGaussianTails
import ColdStartV13.ScheduledComparisonLaw
import Mathlib.MeasureTheory.Function.L2Space

/-! Uniform noncompact envelopes on the scheduled comparison array
input. The Gaussian exponential moment has already been proved for
the actual finite history and noise; here it is converted to a single
dominator valid throughout a parameter family of linearly growing maps. -/
namespace ColdStartV13.VisitActualArrayEnvelope
open MeasureTheory
open ColdStartV13.ExponentialSquareMoment ColdStartV13.SourceGaussianTails

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace E]

omit [MeasurableSpace E] in
theorem polynomial_le_positive_gaussian {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ r ≥ 0, (1+r)^n ≤ C * Real.exp (a*r^2) := by
  obtain ⟨C,hC,hPoly⟩ := polynomial_absorbed_in_gaussian ha n
  refine ⟨C,hC,fun r hr => ?_⟩
  have h' : (1+r)^n * Real.exp (-a*r^2) ≤ C := by
    refine (hPoly r hr).trans ?_
    apply mul_le_of_le_one_right hC.le
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
  have hh := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (a*r^2))
  rw [mul_assoc, ← Real.exp_add] at hh
  convert hh using 1
  · have hz : -a*r^2 + a*r^2 = 0 := by ring
    rw [hz, Real.exp_zero, mul_one]

/-- An actual scalar pullback bounded polynomially in its current
state has one common fixed-law envelope for all parameters, including
when the maps and fields vary in that parameter. -/
theorem uniform_polynomial_pullback {T : Type*} {μ : Measure E} (hμ : HasMoment μ)
    (Y : T → E → F) (D : T → E → ℝ) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (n : ℕ) (hY : ∀ t z, ‖Y t z‖ ≤ K*(1+‖z‖))
    (hD : ∀ t z, ‖D t z‖ ≤ C*(1+‖Y t z‖)^n) :
    ∃ dom : E → ℝ, Integrable dom μ ∧ ∀ z t, ‖D t z‖ ≤ dom z := by
  obtain ⟨a,ha,haInt⟩ := hμ
  obtain ⟨B,hB,hPoly⟩ := polynomial_le_positive_gaussian ha n
  refine ⟨fun z => (C*(1+K)^n*B)*Real.exp (a*‖z‖^2), haInt.const_mul _, ?_⟩
  intro z t
  have hy0 : 0 ≤ 1+‖Y t z‖ := by positivity
  have hy : 1+‖Y t z‖ ≤ (1+K)*(1+‖z‖) := by
    calc
      1+‖Y t z‖ ≤ 1+K*(1+‖z‖) := add_le_add_right (hY t z) _
      _ ≤ (1+K)*(1+‖z‖) := by nlinarith only [norm_nonneg z]
  calc
    ‖D t z‖ ≤ C*(1+‖Y t z‖)^n := hD t z
    _ ≤ C*((1+K)*(1+‖z‖))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy _) hC
    _ = (C*(1+K)^n)*(1+‖z‖)^n := by rw [mul_pow, mul_assoc]
    _ ≤ (C*(1+K)^n)*(B*Real.exp (a*‖z‖^2)) :=
      mul_le_mul_of_nonneg_left (hPoly _ (norm_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Any one polynomially bounded score or row test lies in L² under
a law with the actual comparison exponential-square tail. -/
theorem polynomial_test_memLp_two {μ : Measure E} (hμ : HasMoment μ)
    (f : E → ℝ) (hf : AEStronglyMeasurable f μ) {C : ℝ} (_hC : 0 ≤ C)
    (n : ℕ) (hb : ∀ x, ‖f x‖ ≤ C*(1+‖x‖)^n) :
    MemLp f 2 μ := by
  obtain ⟨a,ha,hA⟩ := hμ
  obtain ⟨B,hB,hPoly⟩ := polynomial_le_positive_gaussian ha (n*2)
  apply (memLp_two_iff_integrable_sq_norm hf).2
  refine (hA.const_mul (C^2*B)).mono' (hf.norm.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖f x‖^2 ≤ (C*(1+‖x‖)^n)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb x) _
    _ = C^2 * (1+‖x‖)^(n*2) := by rw [mul_pow, pow_mul]
    _ ≤ (C^2*B) * Real.exp (a * ‖x‖^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hPoly _ (norm_nonneg _)) (sq_nonneg _)

omit [MeasurableSpace E] in
theorem uniform_linear_growth_of_lipschitz {T : Type*} (Y : T → E → F)
    {K : NNReal} {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ t, LipschitzWith K (Y t)) (h0 : ∀ t, ‖Y t 0‖ ≤ B) :
    ∀ t z, ‖Y t z‖ ≤ ((K:ℝ)+B)*(1+‖z‖) := by
  intro t z
  have hL := (hLip t).dist_le_mul z 0
  rw [dist_eq_norm, dist_zero_right] at hL
  calc
    ‖Y t z‖ ≤ ‖Y t z - Y t 0‖ + ‖Y t 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (K:ℝ)*‖z‖ + B := add_le_add hL (h0 t)
    _ ≤ _ := by nlinarith only [hB, K.coe_nonneg, norm_nonneg z,
      mul_nonneg hB (norm_nonneg z)]

open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning

/-- Fixed input law of a frozen-history phase and its independent
standard finite physical noise rows. Its moment is not a hypothesis. -/
theorem scheduled_finite_array_input_moment {p d : ℕ} {q L : ℝ}
    (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ × ℝ) (j : ℕ) :
    HasMoment ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)) := by
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  exact prod_hasMoment (phaseLaw_hasMoment F depth ξ history j).2 (baseLaw_exponential _ _ _)

/-- Required uniform noncompact scalar envelope, specialized to the
actual scheduled finite comparison input with no extra moment postulate.
The only hypotheses left here are the chart's uniform linear growth and
the tested derivative's polynomial bound in its current state. -/
theorem scheduled_finite_array_pullback_envelope {T F' : Type*} [NormedAddCommGroup F'] {p d : ℕ} {q L : ℝ}
    (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ × ℝ) (j : ℕ)
    (Y : T → ((Space d × Space d) × NoiseBlock p (depth+1) d) → F')
    (D : T → ((Space d × Space d) × NoiseBlock p (depth+1) d) → ℝ)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (n : ℕ)
    (hY : ∀ t z, ‖Y t z‖ ≤ K*(1+‖z‖))
    (hD : ∀ t z, ‖D t z‖ ≤ C*(1+‖Y t z‖)^n) :
    ∃ dom, Integrable dom ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)) ∧
      ∀ z t, ‖D t z‖ ≤ dom z :=
  uniform_polynomial_pullback (scheduled_finite_array_input_moment F depth ξ history j)
    Y D hK hC n hY hD

/-- L² and hence L¹ for every pointwise polynomial test on an actual
scheduled chart output. For the finite adjoint test use this four times,
for the absolute score, product test, and the two derivative products. -/
theorem scheduled_finite_array_chart_test_memLp {p d : ℕ} {q L : ℝ}
    (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ × ℝ) (j : ℕ)
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    (Y : ((Space d × Space d) × NoiseBlock p (depth+1) d) → V) {K : NNReal}
    (hY : LipschitzWith K Y) (f : V → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hb : ∀ x, ‖f x‖ ≤ C*(1+‖x‖)^n) :
    let μ := ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)).map Y
    AEStronglyMeasurable f μ → MemLp f 2 μ := by
  intro μ hf
  exact polynomial_test_memLp_two
    (map_lipschitz hY (scheduled_finite_array_input_moment F depth ξ history j))
    f hf hC n hb

end ColdStartV13.VisitActualArrayEnvelope
