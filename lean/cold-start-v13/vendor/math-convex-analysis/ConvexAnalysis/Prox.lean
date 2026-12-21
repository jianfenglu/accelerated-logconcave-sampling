/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FenchelMoreau

/-!
# The proximal operator

The proximal point `prox f x` of `f : H → EReal` at `x` minimizes `y ↦ f y + ‖y - x‖² / 2`. For a
proper lower semicontinuous convex `f` on a real Hilbert space it exists, is unique, is
characterized by `x - prox f x ∈ ∂f (prox f x)`, and `prox f` is firmly nonexpansive.

## Main definitions

* `ConvexAnalysis.IsProxAt f p x`: `p` is a proximal point of `f` at `x`, a minimizer of
  `y ↦ f y + ‖y - x‖² / 2` (the base point comes last, as in `HasSubgradientAt f u x`).
* `ConvexAnalysis.prox f x`: the proximal point of `f` at `x`, a minimizer if one exists.

## Main statements

* `ConvexAnalysis.isProxAt_iff_hasSubgradientAt`: for proper convex `f`, `p` is a proximal point
  at `x` iff `x - p ∈ ∂f p`. For every `f`, `x - p ∈ ∂f p` makes `p` the unique proximal point,
  by the three-point inequality `HasSubgradientAt.add_norm_sq_le`, so `prox f x = p`
  (`HasSubgradientAt.prox_eq`).
* `ConvexAnalysis.ConvexFun.exists_isProxAt`: existence of a proximal point for lower
  semicontinuous convex `f` (complete `H`); uniqueness for proper convex `f`, `IsProxAt.eq`.
* `ConvexAnalysis.ConvexFun.prox_eq_iff`: `prox f x = p ↔ x - p ∈ ∂f p`.
* `ConvexAnalysis.ConvexFun.norm_prox_sub_prox_sq_le_inner`: `prox f` is firmly nonexpansive,
  `‖prox f x - prox f y‖² ≤ ⟪prox f x - prox f y, x - y⟫`, hence `1`-Lipschitz.
* `ConvexAnalysis.ConvexFun.prox_add_prox_fenchelConjugate`: the **Moreau decomposition**
  `prox f x + prox f* x = x`.
* `ConvexAnalysis.isProxAt_convexIndicator_iff`: the proximal point of `ι_C` is the nearest point
  of `C`, characterized by `x - p ∈ N_C p` for convex `C`; Mathlib's orthogonal projection onto a
  subspace is `prox` of its indicator (`prox_convexIndicator_submodule`).
* `ConvexAnalysis.isProxAt_const_mul_iff_hasSubgradientAt`: the proximal point of `γ f` is
  characterized by `(x - p) / γ ∈ ∂f p`; `isProxAt_const_mul_iff_forall` in the form
  `f y + ‖y - x‖² / (2γ)`.
* Calculus: `isProxAt_add_inner_iff`, `isProxAt_comp_add_right_iff`; the example
  `prox (½‖·‖²) x = x / 2`.

## Implementation notes

Existence needs no weak compactness. The objective `g y = f y + ‖y - x‖² / 2` is bounded below,
because `f` has an affine minorant (`ConvexFun.exists_affine_minorant`), and it is strongly
convex: by the parallelogram law, `‖a - b‖² / 4 ≤ g a + g b - 2 inf g`. So a minimizing sequence
is a Cauchy sequence, and its limit is a minimizer because `g` is lower semicontinuous. The
characterization `x - p ∈ ∂f p` is proved directly, by comparing `p` with the points
`p + t (y - p)` and letting `t → 0`, so it needs neither the sum rule nor completeness.

Completeness is needed for existence. Let `H` be the finitely supported sequences with the `ℓ²`
inner product, `a = (1 / n) ∈ ℓ² \ H` and `f = ⟪·, a⟫`; the only candidate for a proximal point at
`0` is `-a ∉ H`. Convexity is needed in infinite dimension (the indicator of `{(1 + 1/n) eₙ}` in
`ℓ²` has no nearest point to `0`), and lower semicontinuity (the indicator of an open ball).

`prox f x` is defined for every `f` and `x`, as a choice of a proximal point if one exists and as
`x` otherwise. For `f ≡ ⊤` every point is a proximal point, so `prox ⊤ x` is unspecified.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 12, 14 and 16.

## Tags

proximal operator, proximal point, firmly nonexpansive map, Moreau decomposition, projection,
nearest point
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x y p q : H}

/-- `p` is a proximal point of `f` at `x`: it minimizes `y ↦ f y + ‖y - x‖² / 2`
[BC, Definition 12.23][BC]. -/
def IsProxAt (f : H → EReal) (p x : H) : Prop :=
  ∀ y, f p + ((‖p - x‖ ^ 2 / 2 : ℝ) : EReal) ≤ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal)

omit [InnerProductSpace ℝ H] in
/-- `p` is a proximal point of `f` at `x` iff it minimizes `y ↦ f y + ‖y - x‖² / 2`, in the form
of Mathlib's `IsMinOn`. -/
theorem isProxAt_iff_isMinOn :
    IsProxAt f p x ↔ IsMinOn (fun y ↦ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal)) univ p := by
  simp [IsProxAt, isMinOn_iff]

/-- **Three-point inequality**, for every `f`: if `x - p ∈ ∂f p`, then
`f p + ‖p - x‖² / 2 + ‖y - p‖² / 2 ≤ f y + ‖y - x‖² / 2`. -/
theorem HasSubgradientAt.add_norm_sq_le (h : HasSubgradientAt f (x - p) p) (y : H) :
    f p + ((‖p - x‖ ^ 2 / 2 + ‖y - p‖ ^ 2 / 2 : ℝ) : EReal) ≤
      f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) := by
  obtain ⟨r, hr⟩ := h.exists_coe
  have hy := (hasSubgradientAt_iff_of_eq_coe hr).1 h y
  rw [hr, ← EReal.coe_add]
  refine le_trans ?_ (add_le_add hy le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have e : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - x⟫_ℝ + ‖p - x‖ ^ 2 := by
    rw [show y - x = (y - p) + (p - x) by abel, norm_add_sq_real]
  have e2 : ⟪y - p, x - p⟫_ℝ = -⟪y - p, p - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- If `x - p ∈ ∂f p`, then `p` is a proximal point of `f` at `x`, for every `f`. -/
theorem HasSubgradientAt.isProxAt (h : HasSubgradientAt f (x - p) p) : IsProxAt f p x := by
  intro y
  refine le_trans ?_ (h.add_norm_sq_le y)
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  have := sq_nonneg ‖y - p‖
  linarith

/-- If `x - p ∈ ∂f p`, then `p` is the only proximal point of `f` at `x`, for every `f`. -/
theorem HasSubgradientAt.isProxAt_iff (h : HasSubgradientAt f (x - p) p) :
    IsProxAt f q x ↔ q = p := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ h.isProxAt⟩
  obtain ⟨r, hr⟩ := h.exists_coe
  have h2 := (hq p).trans' (h.add_norm_sq_le q)
  rw [hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have : ‖q - p‖ ^ 2 ≤ 0 := by linarith
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

omit [InnerProductSpace ℝ H] in
/-- At a proximal point of a proper `f`, the value of `f` is finite. -/
theorem IsProxAt.lt_top (hp : IsProper f) (h : IsProxAt f p x) : f p < ⊤ := by
  obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
  have hpz := h z
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  rw [hne, EReal.top_add_coe, top_le_iff] at hpz
  exact (EReal.add_lt_top hz.ne (EReal.coe_ne_top _)).ne hpz

/-- At a proximal point `p` of a proper convex `f` at `x`, `x - p ∈ ∂f p`
[BC, Propositions 12.26 and 16.44][BC] (there for lower semicontinuous `f`). -/
theorem IsProxAt.hasSubgradientAt (hf : ConvexFun f) (hp : IsProper f) (h : IsProxAt f p x) :
    HasSubgradientAt f (x - p) p := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f p = r :=
    ⟨_, (EReal.coe_toReal (h.lt_top hp).ne (hp.ne_bot p)).symm⟩
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s := ⟨_, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
  rw [hs, EReal.coe_le_coe_iff]
  set A := (s - r) - ⟪y - p, x - p⟫_ℝ
  set B := ‖y - p‖ ^ 2 / 2
  -- comparison with `p + t (y - p)`
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + t * B := by
    intro t ht0 ht1
    have hconv := hf.apply_smul_add_smul_le (x := p) (y := y) hr.le hs.le (sub_nonneg.2 ht1)
      ht0.le (sub_add_cancel 1 t)
    have hmin := h ((1 - t) • p + t • y)
    rw [hr, ← EReal.coe_add] at hmin
    have h3 : ((r + ‖p - x‖ ^ 2 / 2 : ℝ) : EReal) ≤
        (((1 - t) * r + t * s + ‖(1 - t) • p + t • y - x‖ ^ 2 / 2 : ℝ) : EReal) := by
      refine hmin.trans ?_
      rw [EReal.coe_add]
      exact add_le_add hconv le_rfl
    rw [EReal.coe_le_coe_iff] at h3
    have e : (1 - t) • p + t • y - x = (p - x) + t • (y - p) := by module
    rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_pow] at h3
    have h4 : ⟪p - x, y - p⟫_ℝ = -⟪y - p, x - p⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [h4] at h3
    have h5 : 0 ≤ t * (A + t * B) := by
      simp only [A, B]
      linear_combination h3
    exact (mul_nonneg_iff_of_pos_left ht0).1 h5
  -- let `t → 0`
  have hA : 0 ≤ A := by
    refine ge_of_tendsto (f := fun t : ℝ ↦ A + t * B) (x := 𝓝[>] 0) ?_ ?_
    · have : Continuous (fun t : ℝ ↦ A + t * B) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using key t ht.1 ht.2
  simp only [A] at hA
  linarith

/-- For proper convex `f`, `p` is a proximal point of `f` at `x` iff `x - p ∈ ∂f p`
[BC, Propositions 12.26 and 16.44][BC] (there for lower semicontinuous `f`). -/
theorem isProxAt_iff_hasSubgradientAt (hf : ConvexFun f) (hp : IsProper f) :
    IsProxAt f p x ↔ HasSubgradientAt f (x - p) p :=
  ⟨fun h ↦ h.hasSubgradientAt hf hp, fun h ↦ h.isProxAt⟩

/-- Proximal points are unique for proper convex `f`. -/
theorem IsProxAt.eq (hf : ConvexFun f) (hp : IsProper f) (h₁ : IsProxAt f p x)
    (h₂ : IsProxAt f q x) : p = q :=
  ((h₁.hasSubgradientAt hf hp).isProxAt_iff.1 h₂).symm

/-- **Firm nonexpansiveness** [BC, Proposition 12.28][BC]: for proximal points `p` at `x` and `q` at
`y` of a proper convex `f`, `‖p - q‖² ≤ ⟪p - q, x - y⟫`. -/
theorem IsProxAt.norm_sub_sq_le_inner (hf : ConvexFun f) (hp : IsProper f) (h₁ : IsProxAt f p x)
    (h₂ : IsProxAt f q y) : ‖p - q‖ ^ 2 ≤ ⟪p - q, x - y⟫_ℝ := by
  have h := inner_sub_sub_nonneg_of_mem_subdifferential (h₁.hasSubgradientAt hf hp)
    (h₂.hasSubgradientAt hf hp)
  rw [show x - p - (y - q) = (x - y) - (p - q) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- Proximal points depend nonexpansively on the base point. -/
theorem IsProxAt.norm_sub_le (hf : ConvexFun f) (hp : IsProper f) (h₁ : IsProxAt f p x)
    (h₂ : IsProxAt f q y) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h := (h₁.norm_sub_sq_le_inner hf hp h₂).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

/-- A lower bound `y ↦ ⟪y, u⟫ - c ≤ f y` bounds the proximal objective below. -/
private theorem coe_le_add_norm_sq {u : H} {c : ℝ} (hmin : ∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y)
    (y : H) :
    ((⟪x, u⟫_ℝ - ‖u‖ ^ 2 / 2 - c : ℝ) : EReal) ≤ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_trans ?_ (add_le_add (hmin y) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have e : ⟪y, u⟫_ℝ = ⟪y - x, u⟫_ℝ + ⟪x, u⟫_ℝ := by rw [inner_sub_left]; ring
  nlinarith [norm_add_sq_real (y - x) u, sq_nonneg ‖y - x + u‖]

/-- Existence of proximal points for proper `f`; see `ConvexFun.exists_isProxAt`. -/
private theorem exists_isProxAt_of_isProper [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x : H) : ∃ p, IsProxAt f p x := by
  set g : H → EReal := fun y ↦ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) with hg
  obtain ⟨u, c, hmin⟩ := hf.exists_affine_minorant hlsc hp.ne_bot
  have hL : ∀ y, ((⟪x, u⟫_ℝ - ‖u‖ ^ 2 / 2 - c : ℝ) : EReal) ≤ g y := coe_le_add_norm_sq hmin
  obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
  have hMbot : ⊥ < ⨅ y, g y := lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iInf hL)
  have hMtop : (⨅ y, g y) < ⊤ :=
    (iInf_le g z).trans_lt (EReal.add_lt_top hz.ne (EReal.coe_ne_top _))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (⨅ y, g y) = m := ⟨_, (EReal.coe_toReal hMtop.ne hMbot.ne').symm⟩
  have hgm : ∀ y, (m : EReal) ≤ g y := fun y ↦ hm ▸ iInf_le g y
  -- a minimizing sequence
  have hseq : ∀ n : ℕ, ∃ y, g y < ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    refine iInf_lt_iff.1 ?_
    rw [hm, EReal.coe_lt_coe_iff]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose y hy using hseq
  -- strong convexity: `‖a - b‖² / 4 ≤ g a + g b - 2 m`
  have hmid : ∀ a b (sa sb : ℝ), g a ≤ sa → g b ≤ sb → ‖a - b‖ ^ 2 / 4 ≤ sa + sb - 2 * m := by
    intro a b sa sb ha hb
    have ha' : f a ≤ ((sa - ‖a - x‖ ^ 2 / 2 : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).2 ha
    have hb' : f b ≤ ((sb - ‖b - x‖ ^ 2 / 2 : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).2 hb
    have hc := hf.apply_smul_add_smul_le ha' hb' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h3 := (hgm ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)).trans (add_le_add hc le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    have e1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - x = (1 / 2 : ℝ) • ((a - x) + (b - x)) := by
      module
    have hpar := parallelogram_law_with_norm ℝ (a - x) (b - x)
    rw [show a - x - (b - x) = a - b by abel] at hpar
    rw [e1, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
    nlinarith
  -- the minimizing sequence is a Cauchy sequence
  have hcau : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ Real.sqrt (8 * (1 / ((N : ℝ) + 1))))
      (fun n k N hn hk ↦ ?_) ?_
    · have h := hmid (y n) (y k) _ _ (hy n).le (hy k).le
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      rw [dist_eq_norm, Real.le_sqrt (norm_nonneg _) (by positivity)]
      linarith
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
      rw [mul_zero] at h1
      have h := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit is a minimizer, by lower semicontinuity of `g`
  have hlscg : LowerSemicontinuous g :=
    hlsc.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hgp : g p ≤ m := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have h1 : ∀ᶠ n in atTop, (c : EReal) < g (y n) := hp.eventually (hlscg p c hc2)
    have h2 : ∀ᶠ n : ℕ in atTop, m + 1 / ((n : ℝ) + 1) < c := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m
      rw [add_zero] at ht
      exact ht.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.1 hc1))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have := hn1.trans (hy n)
    rw [EReal.coe_lt_coe_iff] at this
    linarith
  exact ⟨p, fun w ↦ hgp.trans (hgm w)⟩

/-- **Existence of proximal points** [BC, Proposition 12.15, Definition 12.23][BC]: a lower
semicontinuous convex function on a complete space has a proximal point at every `x`. The proof for
proper `f` takes a minimizing sequence, a Cauchy sequence by strong convexity; if `f` takes the
value `⊥` at `z`, then `z` is a proximal point, and if `f ≡ ⊤`, every point is. -/
theorem ConvexFun.exists_isProxAt [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (x : H) : ∃ p, IsProxAt f p x := by
  by_cases hp : IsProper f
  · exact exists_isProxAt_of_isProper hf hlsc hp x
  rw [isProper_iff, not_and_or] at hp
  rcases hp with hp | hp
  · push Not at hp
    obtain ⟨z, hz⟩ := hp
    rw [le_bot_iff] at hz
    exact ⟨z, fun y ↦ by rw [hz, EReal.bot_add]; exact bot_le⟩
  · rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hp
    refine ⟨x, fun y ↦ ?_⟩
    have : f y = ⊤ := by simpa using hp y
    rw [this, EReal.top_add_coe]
    exact le_top

/-- The proximal point of `f` at `x` [BC, Definition 12.23][BC]: a minimizer of
`y ↦ f y + ‖y - x‖² / 2` if one exists, and `x` otherwise. Minimizers are unique for proper convex
`f` (`IsProxAt.eq`) and exist for lower semicontinuous convex `f` on a complete space
(`ConvexFun.exists_isProxAt`). -/
noncomputable def prox (f : H → EReal) (x : H) : H :=
  open Classical in if h : ∃ p, IsProxAt f p x then h.choose else x

omit [InnerProductSpace ℝ H] in
/-- If a proximal point exists, `prox f x` is one. -/
theorem isProxAt_prox_of_exists (h : ∃ p, IsProxAt f p x) : IsProxAt f (prox f x) x := by
  classical
  rw [prox, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- `prox f x = p` whenever `x - p ∈ ∂f p`, for every `f`. -/
theorem HasSubgradientAt.prox_eq (h : HasSubgradientAt f (x - p) p) : prox f x = p :=
  h.isProxAt_iff.1 (isProxAt_prox_of_exists ⟨p, h.isProxAt⟩)

section Complete

variable [CompleteSpace H]

/-- For a lower semicontinuous convex `f`, `prox f x` is a proximal point. -/
theorem ConvexFun.isProxAt_prox (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (x : H) :
    IsProxAt f (prox f x) x :=
  isProxAt_prox_of_exists (hf.exists_isProxAt hlsc x)

/-- `prox f x = p ↔ x - p ∈ ∂f p` for proper lower semicontinuous convex `f`
[BC, Proposition 16.44][BC]. -/
theorem ConvexFun.prox_eq_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : prox f x = p ↔ HasSubgradientAt f (x - p) p :=
  ⟨fun h ↦ h ▸ (hf.isProxAt_prox hlsc x).hasSubgradientAt hf hp, fun h ↦ h.prox_eq⟩

/-- `x - prox f x ∈ ∂f (prox f x)` for proper lower semicontinuous convex `f`. -/
theorem ConvexFun.hasSubgradientAt_prox (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x : H) : HasSubgradientAt f (x - prox f x) (prox f x) :=
  (hf.prox_eq_iff hlsc hp).1 rfl

/-- `prox f` is firmly nonexpansive [BC, Proposition 12.28][BC]. -/
theorem ConvexFun.norm_prox_sub_prox_sq_le_inner (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x y : H) :
    ‖prox f x - prox f y‖ ^ 2 ≤ ⟪prox f x - prox f y, x - y⟫_ℝ :=
  (hf.isProxAt_prox hlsc x).norm_sub_sq_le_inner hf hp (hf.isProxAt_prox hlsc y)

/-- `prox f` is nonexpansive. -/
theorem ConvexFun.norm_prox_sub_prox_le (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x y : H) : ‖prox f x - prox f y‖ ≤ ‖x - y‖ :=
  (hf.isProxAt_prox hlsc x).norm_sub_le hf hp (hf.isProxAt_prox hlsc y)

/-- `prox f` is `1`-Lipschitz. -/
theorem ConvexFun.lipschitzWith_prox (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : LipschitzWith 1 (prox f) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact hf.norm_prox_sub_prox_le hlsc hp x y

/-- `prox f` is continuous, for a proper lower semicontinuous convex `f`. -/
theorem ConvexFun.continuous_prox (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : Continuous (prox f) :=
  (hf.lipschitzWith_prox hlsc hp).continuous

/-- The fixed points of `prox f` are the minimizers of `f` [BC, Proposition 12.29][BC]. -/
theorem ConvexFun.prox_eq_self_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : prox f x = x ↔ IsMinOn f univ x := by
  rw [hf.prox_eq_iff hlsc hp, sub_self, ← mem_subdifferential, hp.zero_mem_subdifferential_iff]

/-- **Moreau decomposition** [BC, Theorem 14.3][BC]: `prox f x + prox f* x = x` for proper lower
semicontinuous convex `f`. -/
theorem ConvexFun.prox_add_prox_fenchelConjugate (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x : H) :
    prox f x + prox (fenchelConjugate f) x = x := by
  have h := (hf.hasSubgradientAt_prox hlsc hp x).hasSubgradientAt_fenchelConjugate
  have hq : prox (fenchelConjugate f) x = x - prox f x :=
    HasSubgradientAt.prox_eq (by rwa [sub_sub_cancel])
  rw [hq, add_sub_cancel]

/-- `id - prox f = prox f*`, by the Moreau decomposition. -/
theorem ConvexFun.sub_prox_eq (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x : H) : x - prox f x = prox (fenchelConjugate f) x :=
  (eq_sub_of_add_eq' (hf.prox_add_prox_fenchelConjugate hlsc hp x)).symm

/-- `id - prox f` is firmly nonexpansive. -/
theorem ConvexFun.norm_sub_prox_sub_sub_prox_sq_le_inner (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x y : H) :
    ‖(x - prox f x) - (y - prox f y)‖ ^ 2 ≤ ⟪(x - prox f x) - (y - prox f y), x - y⟫_ℝ := by
  rw [hf.sub_prox_eq hlsc hp, hf.sub_prox_eq hlsc hp]
  exact (convexFun_fenchelConjugate f).norm_prox_sub_prox_sq_le_inner
    (lowerSemicontinuous_fenchelConjugate f) (hp.isProper_fenchelConjugate hf hlsc) x y

/-- `id - prox f` is nonexpansive. -/
theorem ConvexFun.norm_sub_prox_sub_sub_prox_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x y : H) :
    ‖(x - prox f x) - (y - prox f y)‖ ≤ ‖x - y‖ := by
  rw [hf.sub_prox_eq hlsc hp, hf.sub_prox_eq hlsc hp]
  exact (convexFun_fenchelConjugate f).norm_prox_sub_prox_le
    (lowerSemicontinuous_fenchelConjugate f) (hp.isProper_fenchelConjugate hf hlsc) x y

/-- `prox (γ f) x = p ↔ (x - p) / γ ∈ ∂f p` for `γ > 0` [BC, Propositions 16.6 and 16.44][BC]. -/
theorem ConvexFun.prox_const_mul_eq_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) {γ : ℝ} (hγ : 0 < γ) :
    prox (fun y ↦ (γ : EReal) * f y) x = p ↔ HasSubgradientAt f (γ⁻¹ • (x - p)) p := by
  rw [(hf.const_mul hγ.le).prox_eq_iff (lowerSemicontinuous_const_mul hlsc hγ.le)
    (hp.const_mul hγ), ← mem_subdifferential, mem_subdifferential_const_mul_iff hγ,
    mem_subdifferential]

end Complete

section Indicator

omit [InnerProductSpace ℝ H] in
/-- The proximal point of the indicator of a nonempty set `C` is a nearest point of `C`. -/
theorem isProxAt_convexIndicator_iff {C : Set H} (hC : C.Nonempty) :
    IsProxAt (convexIndicator C) p x ↔ p ∈ C ∧ ∀ y ∈ C, ‖p - x‖ ≤ ‖y - x‖ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hC
    have hpC : p ∈ C := by
      by_contra hp
      have := h z
      rw [convexIndicator_of_notMem hp, convexIndicator_of_mem hz, EReal.top_add_coe,
        zero_add, top_le_iff] at this
      exact EReal.coe_ne_top _ this
    refine ⟨hpC, fun y hy ↦ ?_⟩
    have := h y
    rw [convexIndicator_of_mem hpC, convexIndicator_of_mem hy, zero_add, zero_add,
      EReal.coe_le_coe_iff] at this
    nlinarith [norm_nonneg (p - x), norm_nonneg (y - x)]
  · rintro ⟨hpC, hmin⟩ y
    by_cases hy : y ∈ C
    · rw [convexIndicator_of_mem hpC, convexIndicator_of_mem hy, zero_add, zero_add,
        EReal.coe_le_coe_iff]
      have := hmin y hy
      have h0 := norm_nonneg (p - x)
      nlinarith
    · rw [convexIndicator_of_notMem hy, EReal.top_add_coe]
      exact le_top

/-- For a nonempty convex `C`, `p` is the nearest point of `C` to `x` iff `x - p ∈ N_C p`, the
variational characterization of the projection (Mathlib's
`norm_eq_iInf_iff_real_inner_le_zero`). -/
theorem isProxAt_convexIndicator_iff_mem_normalCone {C : Set H} (hC : Convex ℝ C)
    (hne : C.Nonempty) : IsProxAt (convexIndicator C) p x ↔ x - p ∈ normalCone C p := by
  rw [isProxAt_iff_hasSubgradientAt (convexFun_convexIndicator_iff.2 hC)
    (isProper_convexIndicator_iff.2 hne), ← mem_subdifferential, subdifferential_convexIndicator]

/-- A nonempty complete convex set has a nearest point to every `x`, by Mathlib's
`exists_norm_eq_iInf_of_complete_convex`; no completeness of `H` is needed. -/
theorem exists_isProxAt_convexIndicator {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hC : Convex ℝ C) (x : H) : ∃ p, IsProxAt (convexIndicator C) p x := by
  obtain ⟨v, hv, heq⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hC x
  refine ⟨v, (isProxAt_convexIndicator_iff hne).2 ⟨hv, fun y hy ↦ ?_⟩⟩
  rw [norm_sub_rev, heq, norm_sub_rev]
  exact ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨y, hy⟩ : C)

/-- Mathlib's orthogonal projection onto a subspace `K` is `prox` of the indicator of `K`. -/
theorem prox_convexIndicator_submodule (K : Submodule ℝ H) [K.HasOrthogonalProjection] (x : H) :
    prox (convexIndicator (K : Set H)) x = K.starProjection x := by
  refine HasSubgradientAt.prox_eq ?_
  rw [← mem_subdifferential, subdifferential_convexIndicator]
  refine ⟨K.starProjection_apply_mem x, fun y hy ↦ ?_⟩
  have := K.starProjection_inner_eq_zero x (y - K.starProjection x)
    (K.sub_mem hy (K.starProjection_apply_mem x))
  rw [real_inner_comm] at this
  exact this.le

end Indicator

section Calculus

/-- The proximal point of `γ f`, `γ > 0`, is characterized by `(x - p) / γ ∈ ∂f p`
[BC, Propositions 16.6 and 16.44][BC]. -/
theorem isProxAt_const_mul_iff_hasSubgradientAt (hf : ConvexFun f) (hp : IsProper f) {γ : ℝ}
    (hγ : 0 < γ) :
    IsProxAt (fun y ↦ (γ : EReal) * f y) p x ↔ HasSubgradientAt f (γ⁻¹ • (x - p)) p := by
  rw [isProxAt_iff_hasSubgradientAt (hf.const_mul hγ.le) (hp.const_mul hγ), ← mem_subdifferential,
    mem_subdifferential_const_mul_iff hγ, mem_subdifferential]

omit [InnerProductSpace ℝ H] in
/-- A proximal point of `γ f` minimizes `y ↦ f y + ‖y - x‖² / (2γ)`, for every `f`. -/
theorem isProxAt_const_mul_iff_forall {γ : ℝ} (hγ : 0 < γ) :
    IsProxAt (fun y ↦ (γ : EReal) * f y) p x ↔
      ∀ y, f p + ((‖p - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
        f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
  simp only [IsProxAt]
  refine forall_congr' fun y ↦ ?_
  have e : ∀ z : H, ((‖z - x‖ ^ 2 / 2 : ℝ) : EReal) =
      (γ : EReal) * ((‖z - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
    intro z
    rw [← EReal.coe_mul]
    congr 1
    field_simp
  rw [e, e, ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hγ.le)
    (EReal.coe_ne_top γ), ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hγ.le)
    (EReal.coe_ne_top γ), coe_mul_le_coe_mul_iff hγ]

/-- Tilting `f` by `⟪a, ·⟫` shifts the base point: `prox_{f + ⟪a, ·⟫} x = prox_f (x - a)`. -/
theorem isProxAt_add_inner_iff (a : H) :
    IsProxAt (fun y ↦ f y + (⟪a, y⟫_ℝ : EReal)) p x ↔ IsProxAt f p (x - a) := by
  have key : ∀ y : H, ‖y - (x - a)‖ ^ 2 / 2 =
      ⟪a, y⟫_ℝ + ‖y - x‖ ^ 2 / 2 + (‖a‖ ^ 2 / 2 - ⟪a, x⟫_ℝ) := by
    intro y
    rw [show y - (x - a) = (y - x) + a by abel, norm_add_sq_real, inner_sub_left,
      real_inner_comm a y, real_inner_comm a x]
    ring
  simp only [IsProxAt]
  refine forall_congr' fun y ↦ ?_
  rw [key, key, ← (addOrderIso (‖a‖ ^ 2 / 2 - ⟪a, x⟫_ℝ)).le_iff_le]
  simp only [addOrderIso_apply, EReal.coe_add, add_assoc]

omit [InnerProductSpace ℝ H] in
/-- Translation: `prox_{f (· + z)} x = prox_f (x + z) - z`. -/
theorem isProxAt_comp_add_right_iff (z : H) :
    IsProxAt (fun y ↦ f (y + z)) p x ↔ IsProxAt f (p + z) (x + z) := by
  simp only [IsProxAt]
  constructor
  · intro h y
    have := h (y - z)
    rwa [sub_add_cancel, show y - z - x = y - (x + z) by abel,
      show p - x = p + z - (x + z) by abel] at this
  · intro h y
    have := h (y + z)
    rwa [show y + z - (x + z) = y - x by abel, show p + z - (x + z) = p - x by abel] at this

/-- `prox (½‖·‖²) x = x / 2`. -/
theorem prox_half_norm_sq (x : H) :
    prox (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) x = (1 / 2 : ℝ) • x := by
  refine HasSubgradientAt.prox_eq ?_
  rw [hasSubgradientAt_coe_iff]
  intro y
  have e : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by module
  rw [e]
  have := sq_nonneg ‖y - (1 / 2 : ℝ) • x‖
  rw [norm_sub_sq_real, real_inner_comm ((1 / 2 : ℝ) • x) y] at this
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

end Calculus

end ConvexAnalysis
