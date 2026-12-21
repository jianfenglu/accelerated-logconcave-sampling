import ColdStartV13.VisitTerminalBetaGaussianMassMeasure
import ColdStartV13.RelativeDeBruijn
import ColdStartV13.SourceGaussianTails
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
open Real MeasureTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.SourceGaussianTails (polynomial_absorbed_in_gaussian)
open scoped ENNReal
noncomputable section

variable {A E : Type*}
  [NormedAddCommGroup A] [MeasurableSpace A]
  [NormedAddCommGroup E]

/-- Polynomially bounded tests are square-integrable on the same true
Gaussian-dominated measure, including the exact retained Haar marginal.
The constants here are analytic domain witnesses. In particular this
pays the log likelihood itself from quadratic log growth, without
imposing polynomial bounds on conditional score ratios. -/
theorem actual (m : Measure A) (hm : HasGaussianMass m) (f : A→ℝ)
    (hmeas : Measurable f) (hpos : ∀x,0≤f x)
    {C c : ℝ} (hC : 0<C) (hc : 0<c) (hU : ∀x,f x≤C*exp (-c*‖x‖^2))
    (b : A→E) (n : ℕ) {K : ℝ} (_hK : 0≤K)
    (hb : AEStronglyMeasurable b (densityLaw m f))
    (hm' : AEStronglyMeasurable b m)
    (hB : ∀ x,‖b x‖≤K*(1+‖x‖)^n) :
    MemLp b 2 (densityLaw m f) := by
  obtain ⟨J,hJ,hJ'⟩ := polynomial_absorbed_in_gaussian hc (n*2)
  let H := fun x : A=>C*K^2*J*exp (-(c/2)*‖x‖^2)
  have hH : Integrable H m := (hm (c/2) (by positivity)).const_mul _
  have hnorm : Integrable (fun x=>f x*‖b x‖^2) m := by
    refine hH.mono' (hmeas.aestronglyMeasurable.mul (hm'.norm.pow 2)) (ae_of_all _ (fun x=>?_))
    rw [norm_of_nonneg (mul_nonneg (hpos x) (sq_nonneg _))]
    calc
      _ ≤ (C*exp (-c*‖x‖^2))*(K*(1+‖x‖)^n)^2 :=
        mul_le_mul (hU x) (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _) (by positivity)
      _ = C*K^2*((1+‖x‖)^(n*2)*exp (-c*‖x‖^2)) := by
        rw [pow_mul,mul_pow]
        ring
      _ ≤ H x := by
        dsimp [H]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hJ' ‖x‖ (norm_nonneg x))
          (show 0≤C*K^2 by positivity)
  apply (memLp_two_iff_integrable_sq_norm hb).2
  apply (integrable_withDensity_iff_integrable_smul' (μ:=m)
    hmeas.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).2
  apply hnorm.congr
  exact ae_of_all _ (fun x=>by
    change f x * ‖b x‖ ^ 2 = (ENNReal.ofReal (f x)).toReal • ‖b x‖ ^ 2
    rw [ENNReal.toReal_ofReal (hpos x),smul_eq_mul])

end
end ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
#print axioms ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2.actual
