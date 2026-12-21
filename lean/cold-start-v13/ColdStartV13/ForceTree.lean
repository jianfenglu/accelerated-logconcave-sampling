import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Finite force-tree identities for cold-start-local-v13

The root rule and the child rule can have different index sets. Paths are lists,
most recent edge first. Each nesting of `mean` contributes one factor of the
path weight. Thus `levels = h_* - 1` counts the edges **below** a root.
No assertion here that the cosine quadrature has the needed weights, that a
clock is accurate, or that any inputs are independent Gaussian random variables.
-/

namespace ColdStartV13.ForceTree

noncomputable section

variable {I R E : Type*} [Fintype I] [Fintype R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite weighted sum, even when the weights are not normalized. -/
def mean (w : I → ℝ) (f : I → E) : E := ∑ i, w i • f i

theorem mean_sub (w : I → ℝ) (f g : I → E) :
    mean w (fun i => f i - g i) = mean w f - mean w g := by
  simp only [mean, smul_sub, Finset.sum_sub_distrib]

theorem mean_smul (w : I → ℝ) (c : ℝ) (f : I → E) :
    mean w (fun i => c • f i) = c • mean w f := by
  unfold mean
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm (w i) c (f i))

theorem norm_mean_le (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (f : I → E) {a : ℝ} (hf : ∀ i, ‖f i‖ ≤ a) : ‖mean w f‖ ≤ a := by
  calc
    _ ≤ ∑ i, ‖w i • f i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * a := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hw i))
    _ = a := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Unroll an internal correction plus the weighted child returns. -/
def fold (w : I → ℝ) (leaf node : List I → E) : ℕ → List I → E
  | 0, p => leaf p
  | n + 1, p => node p + mean w (fun i => fold w leaf node n (i :: p))

/-- Only leaves contribute, with products of the edge weights. -/
def leaves (w : I → ℝ) (f : List I → E) (n : ℕ) (p : List I) : E :=
  fold w f (fun _ => 0) n p

theorem leaves_succ (w : I → ℝ) (f : List I → E) (n : ℕ) (p : List I) :
    leaves w f (n + 1) p = mean w (fun i => leaves w f n (i :: p)) := by
  simp only [leaves, fold, zero_add]

/-- Sum the changes to internal G coordinates in the projection.
At an individual node the change is exactly the right side of (impl-G)
minus G. The coefficient c is the common physical-tree speed. -/
def clockChange (w : I → ℝ) (c : ℝ) (f : List I → E) (n : ℕ) (p : List I) : E :=
  fold w (fun _ => 0) (fun u => c • (f u - mean w (fun i => f (i :: u)))) n p

/-- All intermediate forces cancel. This is algebraic: no normalization needed. -/
theorem clockChange_eq (w : I → ℝ) (c : ℝ) (f : List I → E) (n : ℕ) (p : List I) :
    clockChange w c f n p = c • (f p - leaves w f n p) := by
  induction n generalizing p with
  | zero => simp [clockChange, leaves, fold]
  | succ n ih =>
    change c • (f p - mean w (fun i => f (i :: p))) +
      mean w (fun i => clockChange w c f n (i :: p)) = _
    simp only [ih, mean_smul, mean_sub, leaves_succ, smul_sub]
    abel

/-- (impl-ideal), lines 704–715. The initial change is B_c − Z with
νᵢ = c·rootᵢ. Both the initial and the internal changes enter the projection
with coefficient s, so the impulse length is b = s·c. -/
theorem project_eq (root : R → ℝ) (w : I → ℝ) (s c : ℝ)
    (P : E) (f : R → List I → E) (n : ℕ) :
    P + s • (-(∑ r, (c * root r) • f r []) +
      mean root (fun r => clockChange w c (f r) n [])) =
    P - (s * c) • mean root (fun r => leaves w (f r) n []) := by
  have initial : (∑ r, (c * root r) • f r []) = c • mean root (fun r => f r []) := by
    simp only [mean, mul_smul, Finset.smul_sum]
  rw [initial]
  simp only [clockChange_eq, mean_smul, mean_sub, mul_smul, smul_sub, smul_add, smul_neg]
  abel

/-- Nonexpansivity for terminal errors and linear accumulation for internal
errors. In §5, after division by the common output weight b_v, the comparison
of off-tree returns uses leaf error D and a negligible error per clock.
Only descendants at the right depths enter the hypotheses. -/
theorem norm_fold_sub_le (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (f g a b : List I → E) (n : ℕ) (p : List I) {D η : ℝ}
    (terminal : ∀ t : List I, t.length = n → ‖f (t ++ p) - g (t ++ p)‖ ≤ D)
    (localErr : ∀ t : List I, t.length < n → ‖a (t ++ p) - b (t ++ p)‖ ≤ η) :
    ‖fold w f a n p - fold w g b n p‖ ≤ D + (n : ℝ) * η := by
  induction n generalizing p with
  | zero => simpa [fold] using terminal [] rfl
  | succ n ih =>
    have step : ∀ i, ‖fold w f a n (i :: p) - fold w g b n (i :: p)‖ ≤
        D + (n : ℝ) * η := by
      intro i
      apply ih
      · intro t ht
        simpa using terminal (t ++ [i]) (by simp [ht])
      · intro t ht
        simpa using localErr (t ++ [i]) (by simpa using ht)
    have atNode : ‖a p - b p‖ ≤ η := by simpa using localErr [] (Nat.succ_pos n)
    rw [fold, fold, add_sub_add_comm, ← mean_sub]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add atNode (norm_mean_le w hw hw1 _ step)).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact le_of_eq (by ac_rfl)

/-- (actual-read) versus (impl-ideal), lines 903–905. Take E to be the
ambient vector space, or an L² normed space for root-mean-square error. -/
theorem impulse_error (root : R → ℝ) (hr : ∀ r, 0 ≤ root r) (hr1 : ∑ r, root r = 1)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (P : E) {b : ℝ} (hb : 0 ≤ b) (f g : R → List I → E) (n : ℕ) {D : ℝ}
    (terminal : ∀ r, ∀ t : List I, t.length = n → ‖f r t - g r t‖ ≤ D) :
    ‖(P - b • mean root (fun r => leaves w (f r) n [])) -
      (P - b • mean root (fun r => leaves w (g r) n []))‖ ≤ b * D := by
  rw [sub_sub_sub_cancel_left, norm_sub_rev, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hb, ← mean_sub]
  apply mul_le_mul_of_nonneg_left _ hb
  apply norm_mean_le root hr hr1
  intro r
  simpa [leaves] using
    (norm_fold_sub_le w hw hw1 (f r) (g r) (fun _ => 0) (fun _ => 0) n []
      (D := D) (η := 0) (by simpa using terminal r) (by simp))

/-- The two expressions for an off-tree comparison return, lines 840–847.
Here Ghat is the approximate clock output; Gstar is the exact one. -/
theorem reference_return (w : I → ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (Q G Ghat Gstar : E) (childQ childReturn : I → E)
    (clock : Ghat = G + δ • (Q - mean w childQ)) :
    mean w childReturn - δ⁻¹ • G + δ⁻¹ • (Ghat - Gstar) =
    Q + mean w (fun i => childReturn i - childQ i) - δ⁻¹ • Gstar := by
  rw [clock, smul_sub, smul_add, inv_smul_smul₀ hδ, mean_sub]
  abel

/-- Squared Euclidean norm of one quadrature rule. -/
def sqMass (w : I → ℝ) : ℝ := ∑ i, w i ^ 2

theorem sqMass_le_half (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (cap : ∀ i, w i ≤ 1 / 2) : sqMass w ≤ 1 / 2 := by
  calc
    _ ≤ ∑ i, w i * (1 / 2) := Finset.sum_le_sum (fun i _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (cap i) (hw i))
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- σ² with n edges remaining to a leaf, §5 lines 745–749.
Equivalently the sum of squared weights of internal nodes in this subtree
when the starting node has mass one. -/
def noiseVariance (w : I → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + sqMass w * noiseVariance w n

theorem noiseVariance_bounds (w : I → ℝ) (h : sqMass w ≤ 1 / 2) (n : ℕ) :
    0 ≤ noiseVariance w n ∧ noiseVariance w n ≤ 2 := by
  have hw : 0 ≤ sqMass w := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  induction n with
  | zero => simp [noiseVariance]
  | succ n ih =>
    rw [noiseVariance]
    exact ⟨add_nonneg zero_le_one (mul_nonneg hw ih.1),
      by linarith [mul_le_mul h ih.2 ih.1 (by linarith : (0 : ℝ) ≤ 1 / 2)]⟩

/-- The internal squared weights used in (gain-length), with the separate
root rule followed by n child levels. -/
theorem internal_sqMass_le_one (root : R → ℝ) (w : I → ℝ)
    (hr : sqMass root ≤ 1 / 2) (hw : sqMass w ≤ 1 / 2) (n : ℕ) :
    ∑ r, root r ^ 2 * noiseVariance w n ≤ 1 := by
  rw [← Finset.sum_mul]
  obtain ⟨ha, hb⟩ := noiseVariance_bounds w hw n
  have hc := mul_le_mul hr hb ha (by linarith : (0 : ℝ) ≤ 1 / 2)
  unfold sqMass at hc
  linarith

end

end ColdStartV13.ForceTree
