import ColdStartV13.ComparisonMomentStep
import Mathlib.Probability.Distributions.Gaussian.Fernique

namespace ColdStartV13.VisitAdjointRawClockGrowth

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {P N E F : Type*} [MeasurableSpace P] [NormedAddCommGroup N]
    [NormedSpace ℝ N] [CompleteSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomial growth of the averaged field follows without a uniform
bound on the independent Gaussian variable. -/
theorem polynomial_gaussian_average (ρ : Measure P) [IsFiniteMeasure ρ]
    (γ : Measure N) [IsGaussian γ] (G : E → P × N → F) (n : ℕ)
    {C : ℝ} (_hC : 0 ≤ C)
    (hG : ∀ y, ∀ᵐ z ∂ρ.prod γ, ‖G y z‖ ≤ C * (1+‖y‖)^n * (1+‖z.2‖)^n) :
    let M := ρ.real Set.univ * (∫ z, (1+‖z‖)^n ∂γ)
    ∀ y, ‖∫ z, G y z ∂ρ.prod γ‖ ≤ (C*M)*(1+‖y‖)^n := by
  intro M y
  have hPow : Integrable (fun z : N => (1+‖z‖)^n) γ := by
    have hLp : MemLp (id : N → N) n γ := IsGaussian.memLp_id _ _ (by simp)
    have hL := (memLp_const (μ:=γ) (p:=(n:ℝ≥0∞)) (1:ℝ)).add hLp.norm
    refine (hL.integrable_norm_pow' (p:=n)).congr (ae_of_all _ fun z => ?_)
    change ‖1+‖z‖‖^n = (1+‖z‖)^n
    rw [Real.norm_of_nonneg (by positivity)]
  let A := C*(1+‖y‖)^n
  have hI : Integrable (fun z : P × N => A*(1+‖z.2‖)^n) (ρ.prod γ) :=
    (hPow.const_mul A).comp_snd ρ
  refine (norm_integral_le_of_norm_le hI (hG y)).trans_eq ?_
  rw [integral_prod _ hI]
  simp only [integral_const_mul,integral_const]
  unfold A M
  rw [smul_eq_mul]
  ring

end
end ColdStartV13.VisitAdjointRawClockGrowth

