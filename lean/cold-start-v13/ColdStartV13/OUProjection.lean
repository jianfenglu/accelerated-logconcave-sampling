import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Discrete squared-increment budget for the OU mark

Source: `cold-start-local-v13.tex`, §2, (ou), lines 263–278.

The Markov sufficiency identity is a hypothesis on the two observation
sigma-algebras (which may also include the same retained data). Gaussian
transition and difference-quotient arguments are not imported or assumed as
global axioms.
-/

open MeasureTheory
open scoped MeasureTheory BigOperators

namespace ColdStartV13.OUProjection

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [IsFiniteMeasure μ] [CompleteSpace E] in
/-- The squared integral of a representative is its squared Hilbert norm in L². -/
private theorem integral_sq_norm_L2 (F : Lp E 2 μ) :
    (∫ ω, ‖F ω‖ ^ 2 ∂μ) = ‖F‖ ^ 2 := by
  calc
    _ = inner ℝ F F := by rw [L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
    _ = _ := real_inner_self_eq_norm_sq F

/-- A conditional expectation of a square-integrable mark is square-integrable. -/
theorem memLp_condExp {m : MeasurableSpace Ω} (hm : m ≤ m₀) {f : Ω → E}
    (hf : MemLp f 2 μ) : MemLp (μ[f | m]) 2 μ :=
  (Lp.memLp (condExpL2 E ℝ hm hf.toLp : Lp E 2 μ)).ae_eq
    (hf.condExpL2_ae_eq_condExp hm)

/-- Pythagoras for L² conditional expectation, in terms of Bochner integrals
and the standard conditional-expectation representatives. -/
theorem integral_sq_norm_sub_condExp {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → E} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω - μ[f | m] ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖f ω‖ ^ 2 ∂μ) - ∫ ω, ‖μ[f | m] ω‖ ^ 2 ∂μ := by
  let F := hf.toLp f
  let P : Lp E 2 μ := condExpL2 E ℝ hm F
  have hF : F =ᵐ[μ] f := hf.coeFn_toLp
  have hP : P =ᵐ[μ] μ[f | m] := hf.condExpL2_ae_eq_condExp hm
  have hD : F - P =ᵐ[μ] fun ω => f ω - μ[f | m] ω :=
    (Lp.coeFn_sub F P).trans (hF.sub hP)
  have hO : inner ℝ P P = inner ℝ F P :=
    inner_condExpL2_eq_inner_fun hm F P (aestronglyMeasurable_condExpL2 hm F)
  have hQ : ‖F - P‖ ^ 2 = ‖F‖ ^ 2 - ‖P‖ ^ 2 := by
    rw [norm_sub_sq_real, ← hO, real_inner_self_eq_norm_sq]
    ring
  have cong (g h : Ω → E) (hh : g =ᵐ[μ] h) :
      (∫ ω, ‖g ω‖ ^ 2 ∂μ) = ∫ ω, ‖h ω‖ ^ 2 ∂μ :=
    integral_congr_ae <| hh.mono fun _ hh₀ => by simp only [hh₀]
  rw [← cong _ _ hD, ← cong _ _ hF, ← cong _ _ hP]
  simpa only [integral_sq_norm_L2] using hQ

/-- For a Markov observation step, take `m` and `m'` to be the σ-algebras of
the earlier and later observations, with any retained data added to both.
Do not assume `m' ≤ m`: the joint conditional expectation (given both
observations) coincides with the earlier mark by Markov sufficiency. The tower
property then gives the exact squared-increment identity in (ou). -/
theorem markov_squared_increment {m m' : MeasurableSpace Ω}
    (hm : m ≤ m₀) (hm' : m' ≤ m₀) {f : Ω → E} (hf : MemLp f 2 μ)
    (hmarkov : μ[f | m ⊔ m'] =ᵐ[μ] μ[f | m]) :
    (∫ ω, ‖μ[f | m] ω - μ[f | m'] ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖μ[f | m] ω‖ ^ 2 ∂μ) - ∫ ω, ‖μ[f | m'] ω‖ ^ 2 ∂μ := by
  have hnext : μ[μ[f | m] | m'] =ᵐ[μ] μ[f | m'] :=
    (condExp_congr_ae hmarkov.symm).trans
      (condExp_condExp_of_le le_sup_right (sup_le hm hm'))
  have h := integral_sq_norm_sub_condExp hm' (memLp_condExp hm hf)
  have hD : (∫ ω, ‖μ[f | m] ω - μ[μ[f | m] | m'] ω‖ ^ 2 ∂μ) =
      ∫ ω, ‖μ[f | m] ω - μ[f | m'] ω‖ ^ 2 ∂μ :=
    integral_congr_ae <| hnext.mono fun ω hω => by simp only [hω]
  have hS : (∫ ω, ‖μ[μ[f | m] | m'] ω‖ ^ 2 ∂μ) =
      ∫ ω, ‖μ[f | m'] ω‖ ^ 2 ∂μ :=
    integral_congr_ae <| hnext.mono fun ω hω => by simp only [hω]
  rw [hD, hS] at h
  exact h

/-- The observation-clock increments spend at most the initial mark energy.
This is the discrete telescoping budget behind the derivative estimate in
(ou), without restricting the observations to nested sigma-algebras. -/
theorem markov_grid_budget (M : ℕ → MeasurableSpace Ω)
    (hm : ∀ j, M j ≤ m₀) {f : Ω → E} (hf : MemLp f 2 μ)
    (hmarkov : ∀ j, μ[f | M j ⊔ M (j + 1)] =ᵐ[μ] μ[f | M j]) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∫ ω, ‖μ[f | M j] ω - μ[f | M (j + 1)] ω‖ ^ 2 ∂μ)
      + (∫ ω, ‖μ[f | M n] ω‖ ^ 2 ∂μ)
      ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add]
    have h := integral_sq_norm_sub_condExp (hm 0) hf
    have hnonneg : 0 ≤ (∫ ω, ‖f ω - μ[f | M 0] ω‖ ^ 2 ∂μ) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith only [h, hnonneg]
  | succ n ih =>
    rw [Finset.sum_range_succ, markov_squared_increment (hm n) (hm (n + 1)) hf (hmarkov n)]
    rw [add_assoc, sub_add_cancel]
    exact ih

end ColdStartV13.OUProjection
