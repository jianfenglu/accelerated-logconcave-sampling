import ColdStartV13.ExponentialSquareMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! Polynomial work terms have the exact L¹/L² envelope from a genuine
exponential-square moment, with no separate high-moment assumption. -/
namespace ColdStartV13.PolynomialMoment
open MeasureTheory Filter ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_one_add_norm_pow {μ : Measure E} (hμ : HasMoment μ) (n : ℕ) :
    Integrable (fun x => (1+‖x‖)^n) μ := by
  obtain ⟨a,ha,hA⟩ := hμ
  let C := (2/a)^n*(n.factorial:ℝ)*Real.exp a
  refine (hA.const_mul C).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^n)]
  have hbase : 1+‖x‖ ≤ (2/a)*(a+a*‖x‖^2) := by
    have h : (2/a)*(a+a*‖x‖^2)=2+2*‖x‖^2 := by field_simp [ha.ne']
    rw [h]
    nlinarith [sq_nonneg (‖x‖-1)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖) hbase n
  rw [mul_pow] at hpow
  have hfac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hE := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (a+a*‖x‖^2) (by positivity) n)
  rw [Real.exp_add] at hE
  exact hpow.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by unfold C; ring))

theorem integrable_of_growth {μ : Measure E} (hμ : HasMoment μ) {f : E→F}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (n : ℕ)
    (hGrowth : ∀ᵐ x ∂μ, ‖f x‖≤C*(1+‖x‖)^n) : Integrable f μ :=
  ((integrable_one_add_norm_pow hμ n).const_mul C).mono' hf hGrowth

theorem memLp_two_of_growth {μ : Measure E} (hμ : HasMoment μ) {f : E→F}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (n : ℕ)
    (hGrowth : ∀ᵐ x ∂μ, ‖f x‖≤C*(1+‖x‖)^n) :
    MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hf).2
  apply integrable_of_growth hμ (hf.norm.pow _) (C:=C^2) (n+n)
  filter_upwards [hGrowth] with x hx
  change ‖(‖f x‖^2 : ℝ)‖ ≤ C^2*(1+‖x‖)^(n+n)
  rw [Real.norm_of_nonneg (sq_nonneg _),pow_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by ring)

end
end ColdStartV13.PolynomialMoment
