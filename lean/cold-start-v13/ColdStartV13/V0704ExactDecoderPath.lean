import ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath
import ColdStartV13.VisitController

/-! Exact center laws on the first-output decoding path in §5, Eq. (impl-path).
There is no premise about mixing: the terminal conditional posterior integrates
exactly to the posterior at the entering observation for every finite depth. -/
namespace ColdStartV13.V0704ExactDecoderPath
open MeasureTheory ProbabilityTheory GaussianPosterior Quadrature QuadratureError VisitGrid VisitController
open VisitGaussianV0704Step79ExactPosteriorPath
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scalar gain of the true decoder's initial row (not the first endpoint of the grid). -/
def firstGain (p : ℕ) : ℝ := node ((2^p)^2) (firstRoot p)/2

/-- Radius of the row reached by following the first output n times after the root. -/
def rayRadius (p : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1-(firstGain p)^2)*(q^2)^n

private theorem first_lt (p : ℕ) : |firstGain p|<1 := by
  have h := node_mem_unitInterval ((2^p)^2) (firstRoot p)
  unfold firstGain
  rw [abs_of_nonneg (by linarith only [h.1])]
  linarith only [h.2]

private theorem radial {q : ℝ} (hq : 0<q) (hQ : q^2≤1/2) :
    |VisitShift.endpoint (q^2)|<1 ∧ Real.sqrt (1-(VisitShift.endpoint (q^2))^2)=q^2 := by
  have hs : 0≤1-(q^2)^2 := by
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hQ)]
  have h := Real.sq_sqrt hs
  unfold VisitShift.endpoint
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨?_,by rw [h,sub_sub_cancel,Real.sqrt_sq (sq_nonneg q)]⟩
  by_contra! hn
  nlinarith [sq_pos_of_pos (sq_pos_of_pos hq),mul_nonneg (sub_nonneg.mpr hn)
    (by positivity : 0≤Real.sqrt (1-(q^2)^2)+1)]

private theorem radius_pos (p : ℕ) {q : ℝ} (hq : 0<q) (n : ℕ) : 0<rayRadius p q n := by
  have ht := abs_lt.mp (first_lt p)
  have h : 0<1-(firstGain p)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ht.2) (by linarith only [ht.1] : 0<1+firstGain p)]
  unfold rayRadius
  exact mul_pos (Real.sqrt_pos.mpr h) (pow_pos (sq_pos_of_pos hq) _)

theorem step_markov (π : Measure E) [IsProbabilityMeasure π] {r : ℝ} (hr : 0<r) (g : ℝ) :
    IsMarkovKernel (step π r g) := by
  let : IsMarkovKernel (posteriorKernel π r) := posteriorKernel_markov π hr
  unfold step
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The unsmoothed, exact Gaussian-observation center distribution. Each successor
uses the actual local scalar gain and the preceding (not the terminal) radius. -/
def rayLaw (π : Measure E) [IsProbabilityMeasure π] (p : ℕ) (q : ℝ) (x : E) : ℕ→Measure E
  | 0 => fromPrior π x 1 (firstGain p) (Real.sqrt (1-(firstGain p)^2))
  | n+1 => step π (rayRadius p q n) (VisitShift.endpoint (q^2)) ∘ₘ rayLaw π p q x n

theorem ray_probability (π : Measure E) [IsProbabilityMeasure π] (p : ℕ) {q : ℝ}
    (hq : 0<q) (x : E) (n : ℕ) : IsProbabilityMeasure (rayLaw π p q x n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (fromPrior π x 1 (firstGain p) _)
    rw [←step_apply π one_pos]
    let := step_markov π one_pos (firstGain p)
    infer_instance
  | succ n ih =>
    let := ih
    let := step_markov π (radius_pos p hq n) (VisitShift.endpoint (q^2))
    change IsProbabilityMeasure (step π (rayRadius p q n) _ ∘ₘ rayLaw π p q x n)
    infer_instance

/-- No arbitrary terminal law, comparison oracle, or mixture premise remains on
the exact side of the smoothing estimate. In the manuscript n = k/2−1. -/
theorem terminal_mix (π : Measure E) [IsProbabilityMeasure π] (p : ℕ) {q : ℝ} (hq : 0<q)
    (hQ : q^2≤1/2) (x : E) (n : ℕ) :
    posteriorKernel π (rayRadius p q n) ∘ₘ rayLaw π p q x n=posteriorKernel π 1 x := by
  induction n with
  | zero =>
    simpa only [rayLaw,rayRadius,pow_zero,mul_one,one_mul,posteriorKernel_apply] using
      (single π x one_pos (first_lt p))
  | succ n ih =>
    have h := radial hq hQ
    have e : rayRadius p q (n+1)=rayRadius p q n*Real.sqrt (1-(VisitShift.endpoint (q^2))^2) := by
      rw [h.2]
      simp only [rayRadius,pow_succ,mul_assoc]
    rw [rayLaw,e,mix π _ (radius_pos p hq n) h.1,ih]

end
end ColdStartV13.V0704ExactDecoderPath
#print axioms ColdStartV13.V0704ExactDecoderPath.terminal_mix
