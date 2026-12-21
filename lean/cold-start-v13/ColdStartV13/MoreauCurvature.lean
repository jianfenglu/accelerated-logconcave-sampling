import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Curvature of the unit-parameter Moreau envelope

The v13 fallback (§ large condition numbers) smooths its s-strongly convex
potential with unit quadratic penalty. This module verifies its exact
strong convexity coefficient s/(1+s), equivalent to 1/(1+1/s) for s>0,
given a family of exact proximal minimizers. It does not construct that
family, prove the preceding rounding claims, or analyze the LMC chain.
-/

namespace ColdStartV13.MoreauCurvature

open Set RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def objective (V : E → ℝ) (x z : E) : ℝ := V z + ‖z - x‖^2 / 2

def envelope (V : E → ℝ) (p : E → E) (x : E) : ℝ := objective V x (p x)

def IsUnitProx (V : E → ℝ) (p : E → E) : Prop :=
  ∀ x z : E, objective V x (p x) ≤ objective V x z

omit [InnerProductSpace ℝ E] in
theorem envelope_eq_iInf {V : E → ℝ} {p : E → E} (h : IsUnitProx V p) (x : E) :
    envelope V p x = ⨅ z, objective V x z := by
  apply le_antisymm
  · exact le_ciInf (h x)
  · apply ciInf_le _ (p x)
    exact ⟨objective V x (p x), fun y ⟨z, hz⟩ => hz ▸ h x z⟩

private theorem norm_mix_sq (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖^2 = a * ‖u‖^2 + b * ‖v‖^2 - a*b*‖u-v‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have he : b = 1-a := by linarith
  rw [he]
  ring

/-- Completing the square for the two quadratic penalties, with no
smoothness or transport assumption. -/
theorem split_bound (u v : E) {s : ℝ} (hs : 0 ≤ s) :
    (s/(1+s))/2 * ‖u‖^2 ≤ s/2 * ‖v‖^2 + ‖u-v‖^2/2 := by
  have hs' : 0 < 1+s := by linarith
  refine le_of_mul_le_mul_left ?_ hs'
  have hsq : 0 ≤ ‖u - (1+s) • v‖^2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hs'.le] at hsq
  rw [norm_sub_sq_real]
  have hcancel : (1+s) * ((s/(1+s))/2 * ‖u‖^2) = s/2 * ‖u‖^2 := by
    field_simp
  rw [hcancel]
  nlinarith only [hsq]

/-- Exact strong convexity coefficient of the Moreau envelope used in the fallback. -/
theorem strongConvexOn_envelope {s : ℝ} {V : E → ℝ} {p : E → E}
    (hs : 0 ≤ s) (hV : StrongConvexOn univ s V) (h : IsUnitProx V p) :
    StrongConvexOn univ (s/(1+s)) (envelope V p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hx := hV.2 (mem_univ (p x)) (mem_univ (p y)) ha hb hab
  change V (a • (p x) + b • (p y)) ≤
    a * V (p x) + b * V (p y) - a*b*(s/2 * ‖p x - p y‖^2) at hx
  have hbq := norm_mix_sq (p x - x) (p y - y) ha hb hab
  have hsplit := split_bound (x-y) (p x-p y) hs
  have herr : (p x - x) - (p y - y) = -((x-y)-(p x-p y)) := by abel
  rw [herr, norm_neg] at hbq
  change envelope V p (a • x + b • y) ≤
    a * envelope V p x + b * envelope V p y - a*b*((s/(1+s))/2 * ‖x-y‖^2)
  refine (h (a • x + b • y) (a • (p x) + b • (p y))).trans ?_
  unfold envelope objective
  rw [show a • p x + b • p y - (a • x + b • y) = a • (p x - x) + b • (p y - y) by
    simp only [smul_sub]; abel, hbq]
  have hmul := mul_le_mul_of_nonneg_left hsplit (mul_nonneg ha hb)
  linarith only [hx, hmul]

theorem curvature_eq {s : ℝ} (hs : 0 < s) : s/(1+s) = 1/(1+1/s) := by
  have h1 : 0 < 1 + 1/s := by positivity
  have h2 : 0 < 1+s := by positivity
  field_simp; ring

end

end ColdStartV13.MoreauCurvature
