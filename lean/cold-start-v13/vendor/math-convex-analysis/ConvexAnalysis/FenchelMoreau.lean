/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
Local change: use the Lean/Mathlib 4.34-era name for finite-dimensional completeness.
-/
module

public import ConvexAnalysis.Conjugate
public import ConvexAnalysis.SubgradientExistence

/-!
# The Fenchel–Moreau theorem

A lower semicontinuous convex function `f : H → EReal` on a real Hilbert space that never takes the
value `⊥` is the supremum of its continuous affine minorants, and so equals its biconjugate `f**`.
Consequences: `∂f* = (∂f)⁻¹`, properness of `f*`, `f**` as the lower semicontinuous convex hull,
and closed convex sets through their support functions.

## Main statements

* `ConvexAnalysis.ConvexFun.exists_affine_minorant_of_lt`: a lower semicontinuous convex
  `f : H → EReal` that never takes the value `⊥` is the supremum of its continuous affine
  minorants: every point `(x, t)` with `t < f x` lies strictly below some affine minorant
  `⟪·, u⟫ - c` of `f`; `ConvexAnalysis.ConvexFun.exists_affine_minorant`: such a minorant exists.
* `ConvexAnalysis.ConvexFun.fenchelConjugate_fenchelConjugate_eq`: the **Fenchel–Moreau
  theorem**, `f** = f` for lower semicontinuous convex `f` that never takes the value `⊥` (proper,
  or `≡ ⊤`).
* `ConvexAnalysis.fenchelConjugate_fenchelConjugate_eq_iff`: `f** = f` iff `f` is convex, lower
  semicontinuous, and proper or `≡ ⊤` or `≡ ⊥`.
* `ConvexAnalysis.le_fenchelConjugate_fenchelConjugate`: `f**` lies above every proper lower
  semicontinuous convex minorant of `f`, so it is the lower semicontinuous convex hull of `f`.
* `ConvexAnalysis.ConvexFun.hasSubgradientAt_fenchelConjugate_iff`: `x ∈ ∂f* u ↔ u ∈ ∂f x`, that
  is, `∂f* = (∂f)⁻¹`.
* `ConvexAnalysis.IsProper.isProper_fenchelConjugate`: the conjugate of a proper lower
  semicontinuous convex function is proper.
* `ConvexAnalysis.fenchelConjugate_fenchelConjugate_coe`, and
  `ConvexAnalysis.fenchelConjugate_fenchelConjugate_coe_add_convexIndicator` for `f : H → ℝ`
  convex and lower semicontinuous on a closed convex set, the shape of Mathlib's
  `ConvexOn.sSup_affine_eq`.
* `ConvexAnalysis.fenchelConjugate_supportFunction`: `σ_C* = ι_C` for closed convex `C`, and
  `ι_C** = ι` of the closed convex hull.
* `ConvexAnalysis.mem_closedConvexHull_iff_forall_inner_le_supportFunction`: the closed convex
  hull is the intersection of the half-spaces `⟪·, u⟫ ≤ σ_C u`.

## Implementation notes

The epigraph of `f` is closed and convex in `H × ℝ`, so Hahn–Banach separates a point `(x, t)`
below it by a functional `(y, s) ↦ ⟪y, v⟫ + s α` with `α ≤ 0`. If `α < 0`, the separating
hyperplane is the graph of an affine minorant (`affine_le_of_forall_mem_epigraph_le`). If `α = 0`
the hyperplane is vertical: then `⟪·, v⟫ < σ` on `dom f` and `⟪x, v⟫ > σ`, and adding a large
multiple of `⟪·, v⟫ - σ` to some affine minorant (which exists by the first case, at a point of
the domain) gives one above `t` at `x`.

Completeness of `H` is needed for the results of this file (the facts on conjugates in
`ConvexAnalysis.Conjugate` hold without it). Let `H` be the finitely supported sequences with the
`ℓ²` inner product and `a = (1 / n) ∈ ℓ² \ H`. Then `f = ⟪·, a⟫` is continuous and linear, but
no `u ∈ H` gives an affine minorant, so `f* ≡ ⊤` and `f** ≡ ⊥ ≠ f`.
Mathlib's `ConvexOn.exists_affine_le_of_lt` and `ConvexOn.sSup_affine_eq` work with
`StrongDual` functionals instead, in locally convex spaces, for real valued `f` on a closed
convex set and points of that set; ours give vectors of `H`, allow the value `⊤`, and points
outside the domain.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 7, 9, 13 and 16.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 12.1,
  12.2, 13.1 and 13.2, Corollary 23.5.1.

## Tags

Fenchel–Moreau theorem, biconjugate, affine minorant, lower semicontinuous convex hull, support
function, closed convex hull
-/

public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f g : H → EReal}

omit [CompleteSpace H] in
/-- Separation of a point below the epigraph of a lower semicontinuous convex function with
nonempty domain, by a functional `φ` with `φ (0, 1) ≤ 0`. -/
private theorem exists_separation_of_lt (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hdom : (effectiveDomain f).Nonempty) {x : H} {t : ℝ} (ht : (t : EReal) < f x) :
    ∃ φ : StrongDual ℝ (H × ℝ), ∃ σ : ℝ, φ ((0 : H), (1 : ℝ)) ≤ 0 ∧
      (∀ p ∈ epigraph f, φ p < σ) ∧ σ < φ (x, t) := by
  have hcl : IsClosed (epigraph f) :=
    ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph.1 hlsc
  have hnot : ((x, t) : H × ℝ) ∉ epigraph f := fun h ↦ (not_le.2 ht) h
  obtain ⟨φ, σ, hφ, hσ⟩ := geometric_hahn_banach_closed_point hf hcl hnot
  refine ⟨φ, σ, ?_, hφ, hσ⟩
  -- the epigraph is unbounded above, so `φ (0, 1) ≤ 0`
  by_contra hα
  rw [not_le] at hα
  obtain ⟨y₀, hy₀⟩ := hdom
  obtain ⟨s₀, hs₀⟩ := mem_effectiveDomain_iff_exists_le.1 hy₀
  set α := φ ((0 : H), (1 : ℝ))
  set D := σ - φ (y₀, 0) - s₀ * α
  have hl0 : 0 ≤ |D| / α + 1 := by positivity
  have h := hφ (y₀, s₀ + (|D| / α + 1))
    (hs₀.trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right hl0)))
  rw [strongDual_prod_apply φ y₀] at h
  have h0 : φ (y₀, 0) = φ.comp (ContinuousLinearMap.inl ℝ H ℝ) y₀ := rfl
  have e : (s₀ + (|D| / α + 1)) * α = s₀ * α + |D| + α := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hα.ne', one_mul]
    ring
  rw [e] at h
  linarith [le_abs_self D]

/-- A lower semicontinuous convex function that never takes the value `⊥` has a continuous
affine minorant [BC, Theorem 9.20][BC] (there for proper `f`); compare
[R, Corollary 12.1.2][R]. -/
theorem ConvexFun.exists_affine_minorant (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) : ∃ u : H, ∃ c : ℝ, ∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y := by
  rcases (effectiveDomain f).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · refine ⟨0, 0, fun y ↦ ?_⟩
    have : f y = ⊤ := by simpa [effectiveDomain] using (eq_empty_iff_forall_notMem.1 h y)
    simp [this]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r :=
    ⟨(f x₀).toReal, (EReal.coe_toReal hx₀.ne (hbot x₀)).symm⟩
  obtain ⟨φ, σ, hα, hφ, hσ⟩ := exists_separation_of_lt hf hlsc ⟨x₀, hx₀⟩
    (x := x₀) (t := r - 1) (by rw [hr, EReal.coe_lt_coe_iff]; linarith)
  rcases hα.lt_or_eq with hα | hα
  · exact ⟨_, _, affine_le_of_forall_mem_epigraph_le φ hα fun p hp ↦ (hφ p hp).le⟩
  · -- a vertical hyperplane cannot separate `(x₀, r - 1)` from `(x₀, r)`
    have h := hφ (x₀, r) hr.le
    rw [strongDual_prod_apply φ x₀, hα, mul_zero, add_zero] at h
    rw [strongDual_prod_apply φ x₀, hα, mul_zero, add_zero] at hσ
    exact absurd (h.trans hσ) (lt_irrefl _)

/-- A lower semicontinuous convex function that never takes the value `⊥` is the supremum of its
continuous affine minorants: if `t < f x`, there is an affine minorant `⟪·, u⟫ - c` of `f` with
`t < ⟪x, u⟫ - c` [BC, Corollary 13.42][BC], [R, Theorem 12.1][R] (there for closed convex
functions on `ℝⁿ`). -/
theorem ConvexFun.exists_affine_minorant_of_lt (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) {x : H} {t : ℝ} (ht : (t : EReal) < f x) :
    ∃ u : H, ∃ c : ℝ, (∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y) ∧ t < ⟪x, u⟫_ℝ - c := by
  rcases (effectiveDomain f).eq_empty_or_nonempty with hdom | hdom
  · -- `f ≡ ⊤`: every affine function is a minorant
    refine ⟨0, -(t + 1), fun y ↦ ?_, by simp⟩
    have : f y = ⊤ := by simpa [effectiveDomain] using (eq_empty_iff_forall_notMem.1 hdom y)
    simp [this]
  obtain ⟨φ, σ, hα, hφ, hσ⟩ := exists_separation_of_lt hf hlsc hdom ht
  set v := (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))
  rw [strongDual_prod_apply_eq_inner] at hσ
  rcases hα.lt_or_eq with hα | hα
  · refine ⟨_, _, affine_le_of_forall_mem_epigraph_le φ hα fun p hp ↦ (hφ p hp).le, ?_⟩
    rw [real_inner_smul_right, ← mul_sub, lt_inv_mul_iff₀ (neg_pos.2 hα)]
    linarith
  -- a vertical hyperplane: tilt an affine minorant by a large multiple of `⟪·, v⟫ - σ`
  rw [hα, mul_zero, add_zero] at hσ
  have hφ' : ∀ y (s : ℝ), f y ≤ s → ⟪y, v⟫_ℝ < σ := fun y s hs ↦ by
    have h := hφ (y, s) hs
    rwa [strongDual_prod_apply_eq_inner, hα, mul_zero, add_zero] at h
  obtain ⟨u₀, c₀, h₀⟩ := hf.exists_affine_minorant hlsc hbot
  set a := ⟪x, u₀⟫_ℝ - c₀
  set lam := (|t - a| + 1) / (⟪x, v⟫_ℝ - σ)
  have hgap : 0 < ⟪x, v⟫_ℝ - σ := by linarith
  have hlam : 0 ≤ lam := by positivity
  refine ⟨u₀ + lam • v, c₀ + lam * σ, fun y ↦ ?_, ?_⟩
  · rcases eq_or_ne (f y) ⊤ with hy | hy
    · rw [hy]
      exact le_top
    obtain ⟨s, hs⟩ := mem_effectiveDomain_iff_exists_le.1 (lt_top_iff_ne_top.2 hy)
    have hyv := hφ' y s hs
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h₀ y)
    rw [inner_add_right, real_inner_smul_right]
    nlinarith
  · rw [inner_add_right, real_inner_smul_right]
    have e : lam * (⟪x, v⟫_ℝ - σ) = |t - a| + 1 := div_mul_cancel₀ _ hgap.ne'
    have e' : ⟪x, u₀⟫_ℝ + lam * ⟪x, v⟫_ℝ - (c₀ + lam * σ) = a + lam * (⟪x, v⟫_ℝ - σ) := by
      simp only [a]
      ring
    rw [e', e]
    linarith [le_abs_self (t - a)]

/-- **Fenchel–Moreau theorem** [BC, Theorem 13.37][BC], [R, Theorem 12.2][R]: a lower semicontinuous
convex function that never takes the value `⊥` (a proper one, or `⊤`) equals its biconjugate. [BC]
states it for proper `f`, as an equivalence (the converse is
`ConvexAnalysis.fenchelConjugate_fenchelConjugate_eq_iff`). -/
theorem ConvexFun.fenchelConjugate_fenchelConjugate_eq (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    fenchelConjugate (fenchelConjugate f) = f := by
  ext x
  refine le_antisymm (fenchelConjugate_fenchelConjugate_le f x) (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨t, hct, htf⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨u, d, hmin, htd⟩ := hf.exists_affine_minorant_of_lt hlsc hbot htf
  have hfu : fenchelConjugate f u ≤ d :=
    fenchelConjugate_le_iff'.2 fun y ↦ by
      rw [← EReal.coe_sub]
      exact hmin y
  calc c < t := hct
    _ < ((⟪x, u⟫_ℝ - d : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 htd
    _ = ((⟪u, x⟫_ℝ : ℝ) : EReal) - d := by rw [EReal.coe_sub, real_inner_comm]
    _ ≤ ((⟪u, x⟫_ℝ : ℝ) : EReal) - fenchelConjugate f u := EReal.sub_le_sub le_rfl hfu
    _ ≤ fenchelConjugate (fenchelConjugate f) x := inner_sub_le_fenchelConjugate _ u x

/-- `f** = f` iff `f` is convex, lower semicontinuous, and proper or identically `⊤` or `⊥`. -/
theorem fenchelConjugate_fenchelConjugate_eq_iff :
    fenchelConjugate (fenchelConjugate f) = f ↔
      ConvexFun f ∧ LowerSemicontinuous f ∧ (IsProper f ∨ f = ⊤ ∨ f = ⊥) := by
  constructor
  · intro h
    refine ⟨h ▸ convexFun_fenchelConjugate _, h ▸ lowerSemicontinuous_fenchelConjugate _, ?_⟩
    by_cases hbot : ∃ x, f x = ⊥
    · obtain ⟨x, hx⟩ := hbot
      have h1 : fenchelConjugate f = ⊤ := funext (fenchelConjugate_eq_top_of_eq_bot hx)
      rw [h1, fenchelConjugate_top] at h
      exact .inr (.inr h.symm)
    · push Not at hbot
      by_cases hdom : (effectiveDomain f).Nonempty
      · exact .inl ⟨fun x ↦ bot_lt_iff_ne_bot.2 (hbot x), hdom⟩
      · refine .inr (.inl (funext fun x ↦ ?_))
        by_contra hx
        exact hdom ⟨x, lt_top_iff_ne_top.2 hx⟩
  · rintro ⟨hf, hlsc, hp | rfl | rfl⟩
    · exact hf.fenchelConjugate_fenchelConjugate_eq hlsc hp.ne_bot
    · simp
    · simp

/-- `f**` lies above every proper lower semicontinuous convex minorant `g` of `f`: the
biconjugate is the lower semicontinuous convex hull of `f`. Properness of `g` is needed. -/
theorem le_fenchelConjugate_fenchelConjugate (hg : ConvexFun g) (hlsc : LowerSemicontinuous g)
    (hp : IsProper g) (hgf : ∀ x, g x ≤ f x) (x : H) :
    g x ≤ fenchelConjugate (fenchelConjugate f) x := by
  rw [← hg.fenchelConjugate_fenchelConjugate_eq hlsc hp.ne_bot]
  exact fenchelConjugate_anti (fenchelConjugate_anti hgf) x

/-- `∂f* = (∂f)⁻¹` for a lower semicontinuous convex `f` that never takes the value `⊥`
[BC, Corollary 16.30][BC], [R, Corollary 23.5.1][R]: `x ∈ ∂f* u ↔ u ∈ ∂f x`. -/
theorem ConvexFun.hasSubgradientAt_fenchelConjugate_iff (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) {u x : H} :
    HasSubgradientAt (fenchelConjugate f) x u ↔ HasSubgradientAt f u x :=
  ⟨fun h ↦ h.of_hasSubgradientAt_fenchelConjugate
    (by rw [hf.fenchelConjugate_fenchelConjugate_eq hlsc hbot]),
    fun h ↦ h.hasSubgradientAt_fenchelConjugate⟩

/-- The conjugate of a proper lower semicontinuous convex function is proper
[BC, Theorem 13.37][BC], [R, Theorem 12.2][R]. -/
theorem IsProper.isProper_fenchelConjugate (hp : IsProper f) (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) : IsProper (fenchelConjugate f) :=
  isProper_fenchelConjugate_iff.2
    ⟨hp.nonempty_effectiveDomain, hf.exists_affine_minorant hlsc hp.ne_bot⟩

/-- **Fenchel–Moreau for real valued functions**: a lower semicontinuous convex `f : H → ℝ` equals
its biconjugate. -/
theorem fenchelConjugate_fenchelConjugate_coe {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) :
    fenchelConjugate (fenchelConjugate fun x ↦ (f x : EReal)) = fun x ↦ (f x : EReal) :=
  (convexFun_coe_iff.2 hf).fenchelConjugate_fenchelConjugate_eq
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc EReal.coe_strictMono.monotone)
    fun _ ↦ EReal.coe_ne_bot _

/-- Fenchel–Moreau for `f : H → ℝ` convex and lower semicontinuous on a closed convex set `s`
(Mathlib's `ConvexOn.sSup_affine_eq` in this setting); also for `s = ∅`. -/
theorem fenchelConjugate_fenchelConjugate_coe_add_convexIndicator {f : H → ℝ} {s : Set H}
    (hs : IsClosed s) (hf : ConvexOn ℝ s f) (hlsc : LowerSemicontinuousOn f s) :
    fenchelConjugate (fenchelConjugate ((fun x ↦ (f x : EReal)) + convexIndicator s)) =
      (fun x ↦ (f x : EReal)) + convexIndicator s := by
  refine fenchelConjugate_fenchelConjugate_eq_iff.2 ⟨convexFun_coe_add_convexIndicator_iff.2 hf,
    (lowerSemicontinuous_coe_add_convexIndicator_iff hs).2 hlsc, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .inr (.inl (by ext; simp [convexIndicator_empty]))
  · refine .inl ⟨fun y ↦ ?_, x, ?_⟩
    · by_cases hy : y ∈ s <;> simp [hy, convexIndicator_of_mem, convexIndicator_of_notMem]
    · simp [hx, convexIndicator_of_mem]

omit [CompleteSpace H] in
/-- In finite dimension a convex `f : H → ℝ` is continuous, so it equals its biconjugate. -/
theorem fenchelConjugate_fenchelConjugate_coe_of_finiteDimensional [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : ConvexOn ℝ univ f) :
    fenchelConjugate (fenchelConjugate fun x ↦ (f x : EReal)) = fun x ↦ (f x : EReal) :=
  haveI : CompleteSpace H := FiniteDimensional.complete ℝ H
  fenchelConjugate_fenchelConjugate_coe hf hf.locallyLipschitz.continuous.lowerSemicontinuous

/-- A closed convex set is the intersection of the half-spaces `{x | ⟪x, u⟫ ≤ σ_C u}`
[BC, Corollary 7.12][BC]; Mathlib's `RCLike.iInter_halfSpaces_eq'` is the form with dual
functionals. -/
theorem mem_iff_forall_inner_le_supportFunction {C : Set H} (hC : Convex ℝ C)
    (hcl : IsClosed C) {x : H} :
    x ∈ C ↔ ∀ u, ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ supportFunction C u := by
  refine ⟨fun hx u ↦ inner_le_supportFunction hx u, fun h ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · have h0 := h 0
    simp at h0
  have hι := (convexFun_convexIndicator_iff.2 hC).fenchelConjugate_fenchelConjugate_eq
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne).ne_bot
  rw [fenchelConjugate_convexIndicator] at hι
  have hle : convexIndicator C x ≤ 0 := by
    rw [← hι]
    refine iSup_le fun u ↦ ?_
    rw [EReal.sub_nonpos, real_inner_comm]
    exact h u
  by_contra hx
  rw [convexIndicator_of_notMem hx] at hle
  exact absurd hle (by simp)

/-- The closed convex hull of any set `C` is the intersection of the half-spaces
`{x | ⟪x, u⟫ ≤ σ_C u}`; [R, Theorem 13.1][R] states this for convex `C`. -/
theorem mem_closedConvexHull_iff_forall_inner_le_supportFunction {C : Set H} {x : H} :
    x ∈ closedConvexHull ℝ C ↔ ∀ u, ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ supportFunction C u := by
  rw [mem_iff_forall_inner_le_supportFunction convex_closedConvexHull isClosed_closedConvexHull,
    supportFunction_closedConvexHull]

/-- The conjugate of the support function of a closed convex set is its indicator, `σ_C* = ι_C`
[R, Theorem 13.2][R]; also for `C = ∅`. -/
theorem fenchelConjugate_supportFunction {C : Set H} (hC : Convex ℝ C) (hcl : IsClosed C) :
    fenchelConjugate (supportFunction C) = convexIndicator C := by
  rw [← fenchelConjugate_convexIndicator]
  exact fenchelConjugate_fenchelConjugate_eq_iff.2 ⟨convexFun_convexIndicator_iff.2 hC,
    lowerSemicontinuous_convexIndicator_iff.2 hcl, by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · exact .inr (.inl convexIndicator_empty)
      · exact .inl (isProper_convexIndicator_iff.2 hne)⟩

/-- `ι_C**` is the indicator of the closed convex hull of `C`. -/
theorem fenchelConjugate_fenchelConjugate_convexIndicator (C : Set H) :
    fenchelConjugate (fenchelConjugate (convexIndicator C)) =
      convexIndicator (closedConvexHull ℝ C) := by
  rw [fenchelConjugate_convexIndicator, ← supportFunction_closedConvexHull,
    fenchelConjugate_supportFunction convex_closedConvexHull isClosed_closedConvexHull]

end ConvexAnalysis
