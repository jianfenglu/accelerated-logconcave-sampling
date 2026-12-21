import ColdStartV13.QuadratureExact
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From polynomial reproduction to a uniform quadrature-error bound

For the v13 cosine-grid rules, positivity and mass one bound the
quadrature of a residual by its sup norm. Lebesgue integration over
the unit interval gives the same bound, so subtracting an exact
polynomial costs at most twice its uniform residual.

Finite scalar-polynomial combinations with vector coefficients are
reproduced exactly by linearity. This file proves no polynomial
approximation rate, derivative norm bound, or least-squares estimate.
-/

namespace ColdStartV13.QuadratureError

open ColdStartV13.Quadrature ColdStartV13.QuadratureExact
open Finset MeasureTheory Polynomial Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vectorRule (n : ℕ) (D : ℝ) (f : ℝ → E) : E :=
  ∑ i ∈ range (order n + 1), weight n D i • f (node (order n) i)

theorem node_mem_unitInterval (p i : ℕ) : node p i ∈ Icc (0 : ℝ) 1 := by
  unfold node
  exact ⟨by linarith [Real.cos_le_one (angle p i)],
    by linarith [Real.neg_one_le_cos (angle p i)]⟩

theorem vectorRule_sub (n : ℕ) (D : ℝ) (f g : ℝ → E) :
    vectorRule n D (fun x => f x - g x) = vectorRule n D f - vectorRule n D g := by
  simp only [vectorRule, smul_sub, sum_sub_distrib]

theorem norm_vectorRule_le {n : ℕ} {D r : ℝ} (f : ℝ → E) (hw : ∀ i, 0 ≤ weight n D i)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ r) :
    ‖vectorRule n D f‖ ≤ r := by
  calc
    _ ≤ ∑ i ∈ range (order n + 1), ‖weight n D i • f (node (order n) i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (order n + 1), weight n D i * r := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h _ (node_mem_unitInterval _ _)) (hw i)
    _ = _ := by rw [← sum_mul, weight_mass_one, one_mul]

theorem norm_unitIntegral_le {r : ℝ} (f : ℝ → E)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ r) :
    ‖∫ x in (0 : ℝ)..1, f x‖ ≤ r := by
  have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (fun x hx => h x (by
      have hx' := uIoc_subset_uIcc hx
      rwa [Set.uIcc_of_le zero_le_one] at hx'))
  simpa using h'

/-- One residual contributes to the rule and one to the integral. -/
theorem uniform_error_of_exact {n : ℕ} {D r : ℝ} (hw : ∀ i, 0 ≤ weight n D i)
    {f g : ℝ → E}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hExact : vectorRule n D g = ∫ x in (0 : ℝ)..1, g x)
    (hErr : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x - g x‖ ≤ r) :
    ‖vectorRule n D f - (∫ x in (0 : ℝ)..1, f x)‖ ≤ 2*r := by
  have hSub :
      vectorRule n D f - (∫ x in (0 : ℝ)..1, f x) =
        vectorRule n D (fun x => f x - g x) - (∫ x in (0 : ℝ)..1, f x - g x) := by
    rw [vectorRule_sub, intervalIntegral.integral_sub hf hg, hExact]
    abel
  rw [hSub]
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_vectorRule_le _ hw hErr) (norm_unitIntegral_le _ hErr)).trans_eq (by ring))

/-- The true sup residual exists on the compact interval for continuous input
and approximant. No explicit residual constant needs to be supplied. -/
theorem sup_error_of_exact {n : ℕ} {D : ℝ} (hw : ∀ i, 0 ≤ weight n D i)
    {f g : ℝ → E} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hExact : vectorRule n D g = ∫ x in (0 : ℝ)..1, g x) :
    ‖vectorRule n D f - (∫ x in (0 : ℝ)..1, f x)‖ ≤
      2*sSup ((fun x => ‖f x - g x‖) '' Icc (0 : ℝ) 1) := by
  have hbdd := (isCompact_Icc.image_of_continuousOn ((hf.sub hg).norm)).bddAbove
  apply uniform_error_of_exact hw (hf.intervalIntegrable_of_Icc zero_le_one)
    (hg.intervalIntegrable_of_Icc zero_le_one) hExact
  exact fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩

/-- Any finite family of scalar polynomials with vector coefficients, in
particular the monomials of a finite-dimensional vector polynomial. -/
def polyFamily {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E) (x : ℝ) : E :=
  ∑ j ∈ s, (P j).eval x • a j

theorem continuous_polyFamily {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E) :
    Continuous (polyFamily s P a) := by
  unfold polyFamily
  exact continuous_finsetSum _ fun j _ => (Polynomial.continuous _).smul continuous_const


/-- The exact discrete L² identity used for the scalar polynomial fit in
v13 §4. The fitting and derivative/approximation estimates are separate. -/
theorem fejer_integral_eval_sq {n : ℕ} (P : ℝ[X]) (hP : 2 * P.natDegree < order n) :
    (∑ i ∈ range (order n + 1), fejer n i * ((P.eval (node (order n) i))^2)) =
      ∫ x in (0 : ℝ)..1, (P.eval x)^2 := by
  have hdeg : (P^2).natDegree < order n := natDegree_pow_le.trans_lt hP
  simpa only [eval_pow] using fejer_exact (P^2) hdeg

/-- In particular, the manuscript's fitting degree < M and rule order
M² are inside the exactness range for the square. -/
theorem fejer_integral_eval_sq_for_fit {n M : ℕ} (P : ℝ[X])
    (hM : 2 ≤ M) (horder : order n = M^2) (hP : P.natDegree < M) :
    (∑ i ∈ range (order n + 1), fejer n i * ((P.eval (node (order n) i))^2)) =
      ∫ x in (0 : ℝ)..1, (P.eval x)^2 := by
  apply fejer_integral_eval_sq
  rw [horder, pow_two]
  exact (Nat.mul_lt_mul_of_pos_left hP (by decide : 0 < 2)).trans_le
    (Nat.mul_le_mul_right M hM)

section Complete

variable [CompleteSpace E]

/-- The scalar rule reproduces a finite vector polynomial componentwise. -/
theorem vectorRule_polyFamily_of_exact {ι : Type*} (n : ℕ) (D : ℝ)
    (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E)
    (hExact : ∀ j ∈ s, quadrature n D (P j) = ∫ x in (0 : ℝ)..1, (P j).eval x) :
    vectorRule n D (polyFamily s P a) = ∫ x in (0 : ℝ)..1, polyFamily s P a x := by
  unfold vectorRule polyFamily
  simp_rw [smul_sum]
  rw [sum_comm, intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun j hj => ?_
    simp_rw [smul_smul, ← Finset.sum_smul, intervalIntegral.integral_smul_const]
    exact congrArg (fun c : ℝ => c • a j) (hExact j hj)
  · intro j _
    exact ((Polynomial.continuous _).smul continuous_const).intervalIntegrable _ _

theorem fejer_polyFamily_exact {ι : Type*} {n : ℕ}
    (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E)
    (hdeg : ∀ j ∈ s, (P j).natDegree < order n) :
    vectorRule n ((order n : ℝ) - 1) (polyFamily s P a) =
      ∫ x in (0 : ℝ)..1, polyFamily s P a x :=
  vectorRule_polyFamily_of_exact n _ s P a (fun j hj => fejer_exact (P j) (hdeg j hj))

theorem clenshawCurtis_polyFamily_exact {ι : Type*} {n : ℕ}
    (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E)
    (hdeg : ∀ j ∈ s, (P j).natDegree ≤ order n + 1) :
    vectorRule n ((order n : ℝ)^2 - 1) (polyFamily s P a) =
      ∫ x in (0 : ℝ)..1, polyFamily s P a x :=
  vectorRule_polyFamily_of_exact n _ s P a (fun j hj => clenshawCurtis_exact (P j) (hdeg j hj))

theorem fejer_sup_error {ι : Type*} {n : ℕ}
    (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E)
    (hdeg : ∀ j ∈ s, (P j).natDegree < order n)
    {f : ℝ → E} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ‖vectorRule n ((order n : ℝ) - 1) f - (∫ x in (0 : ℝ)..1, f x)‖ ≤
      2*sSup ((fun x => ‖f x - polyFamily s P a x‖) '' Icc (0 : ℝ) 1) :=
  sup_error_of_exact (fun i => (fejer_bounds n i).1) hf
    (continuous_polyFamily s P a).continuousOn (fejer_polyFamily_exact s P a hdeg)

theorem clenshawCurtis_sup_error {ι : Type*} {n : ℕ}
    (s : Finset ι) (P : ι → ℝ[X]) (a : ι → E)
    (hdeg : ∀ j ∈ s, (P j).natDegree ≤ order n + 1)
    {f : ℝ → E} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ‖vectorRule n ((order n : ℝ)^2 - 1) f - (∫ x in (0 : ℝ)..1, f x)‖ ≤
      2*sSup ((fun x => ‖f x - polyFamily s P a x‖) '' Icc (0 : ℝ) 1) :=
  sup_error_of_exact (fun i => (clenshawCurtis_bounds n i).1.le) hf
    (continuous_polyFamily s P a).continuousOn (clenshawCurtis_polyFamily_exact s P a hdeg)

end Complete

end

end ColdStartV13.QuadratureError
