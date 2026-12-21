import ColdStartV13.KineticTerminal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Unconditional iteration of a true conditional energy estimate. -/
namespace ColdStartV13.KineticExpectation
open MeasureTheory Filter
open ColdStartV13.KineticTerminal
open scoped MeasureTheory
noncomputable section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The tower step is exact, even when each iteration conditions on a
different sigma-algebra of already-sampled lengths. -/
theorem expectation_step {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f g : Ω→ℝ} (hf : Integrable f μ) (_hg : Integrable g μ)
    {a c : ℝ} (h : μ[g | m] ≤ᵐ[μ] fun x => a*f x+c) :
    (∫ x, g x ∂μ) ≤ a*(∫ x, f x ∂μ)+c := by
  have hi := integral_mono_ae (integrable_condExp (μ:=μ) (m:=m) (f:=g))
    ((hf.const_mul a).add (integrable_const c)) h
  rw [integral_condExp hm] at hi
  have hS : (∫ x, a*f x+c ∂μ) = (∫ x, a*f x ∂μ) + ∫ _ : Ω, c ∂μ :=
    integral_add (hf.const_mul a) (integrable_const c)
  change (∫ x, g x ∂μ) ≤ ∫ x, a*f x+c ∂μ at hi
  rw [hS,
    integral_const_mul,integral_const,probReal_univ,one_smul] at hi
  exact hi

/-- Applying the v13 conditional recurrence along successive sampled lengths
gives the advertised terminal mean KL without a further recurrence premise
on unconditional means. -/
theorem terminal_mean_kl {m : ℕ→MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀)
    (V H : ℕ→Ω→ℝ) (hV : ∀ n, Integrable (V n) μ) (hH : ∀ n, Integrable (H n) μ)
    {ξ ε C₀ dL : ℝ} {N : ℕ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C₀) (hVpos : 0 ≤ᵐ[μ] V 0) (hV₀ : (∫ x, V 0 x ∂μ) ≤ C₀*dL)
    (hstep : ∀ n, μ[V (n+1) | m n] ≤ᵐ[μ]
      fun x => (1-ξ/131072)*V n x+2*ε^2)
    (hcompare : ∀ n, H n ≤ᵐ[μ] fun x => 8*V n x)
    (hN : 262144*(-Real.log ε) ≤ (N:ℝ)*ξ)
    (hD : dL ≤ ε^(-(1:ℝ)/8)) (hInv : ξ⁻¹ ≤ ε^(-(1:ℝ)/16))
    (hTiny : 4*(C₀+262144)*Real.sqrt ε ≤ 1) :
    (∫ x, H N x ∂μ) ≤ 2*ε := by
  refine terminal_kl_at_most_two (V := fun n => ∫ x, V n x ∂μ)
    (H := fun n => ∫ x, H n x ∂μ) hξ hξ₁ hε hε₁ hC (integral_nonneg_of_ae hVpos) hV₀
    (fun n => expectation_step μ (hm n) (hV n) (hV (n+1)) (hstep n)) ?_ hN hD hInv hTiny
  intro n
  have h := integral_mono_ae (hH n) ((hV n).const_mul 8) (hcompare n)
  rwa [integral_const_mul] at h

end
end ColdStartV13.KineticExpectation
