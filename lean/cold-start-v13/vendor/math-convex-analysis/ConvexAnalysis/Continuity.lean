/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Topology

/-!
# Continuity of extended valued convex functions

A convex function `f : E → EReal` on a real normed space that is bounded above near `x` is
continuous at `x`; in finite dimension this holds at every interior point of the domain. No
properness is needed: a convex function that takes the value `⊥` is `⊥` on the interior of its
domain, and so continuous there.

## Main statements

* `ConvexAnalysis.ConvexFun.eq_bot_of_mem_interior`: a convex function that takes the value `⊥`
  somewhere is `⊥` on the interior of its domain ([R, Theorem 7.2][R] for the relative interior
  on `ℝⁿ`).
* `ConvexAnalysis.ConvexFun.convexOn_toReal`: on a convex subset of the domain where `f > ⊥`, the
  real part of `f` is convex in the sense of Mathlib's `ConvexOn`.
* `ConvexAnalysis.ConvexFun.continuousAt_of_eventually_le`: a convex function that is bounded
  above near `x` is continuous at `x`.
* `ConvexAnalysis.ConvexFun.exists_eventually_le_of_mem_interior`,
  `ConvexAnalysis.ConvexFun.continuousAt_of_mem_interior`: in finite dimension, a convex function is
  bounded above near every interior point of its domain, and continuous there
  ([R, Theorem 10.1][R] for the relative interior).

## Implementation notes

On a ball where `f` is finite, `f` is the coercion of a real valued convex function, and Mathlib's
`ConvexOn.continuousOn_tfae` (bounded above near one point iff continuous on the open set) applies.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 8.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 7.2 and
  10.1.

## Tags

convex function, continuity, extended real valued function, effective domain
-/

public section

open Set Filter Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}

/-- A convex function that takes the value `⊥` somewhere is `⊥` on the interior of its domain.
[R, Theorem 7.2][R] states this for the relative interior of the domain in `ℝⁿ`; here the space
is any real normed space and the interior is taken. -/
theorem ConvexFun.eq_bot_of_mem_interior (hf : ConvexFun f) {z y : E} (hz : f z = ⊥)
    (hy : y ∈ interior (effectiveDomain f)) : f y = ⊥ := by
  -- write `y` as a convex combination of `z` and a point `y + ε • (y - z)` of the domain
  have hc : ContinuousAt (fun ε : ℝ ↦ y + ε • (y - z)) 0 := by fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), y + ε • (y - z) ∈ effectiveDomain f :=
    Filter.Eventually.mono (hc.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hy))
      fun _ h ↦ interior_subset h
  obtain ⟨ε, hε, hεdom⟩ := hev.exists_gt
  obtain ⟨t', ht'⟩ := mem_effectiveDomain_iff_exists_le.1 hεdom
  set a : ℝ := (1 + ε)⁻¹
  set b : ℝ := ε * (1 + ε)⁻¹
  have h1 : 1 + ε ≠ 0 := by linarith
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp
  have hyeq : a • (y + ε • (y - z)) + b • z = y := by
    simp only [a, b, smul_add, smul_sub, smul_smul, mul_comm ε]
    rw [add_assoc, sub_add_cancel, ← add_smul, ← mul_one_add, inv_mul_cancel₀ h1, one_smul]
  by_contra hne
  obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 hne)
  have hb : 0 < b := by positivity
  have hle := hf.apply_smul_add_smul_le ht' (show f z ≤ ((c - a * t' - 1) / b : ℝ) by simp [hz])
    (by positivity) hb.le hab
  rw [hyeq] at hle
  have := EReal.coe_lt_coe_iff.1 (hc.trans_le hle)
  rw [mul_div_cancel₀ _ hb.ne'] at this
  linarith

/-- If a convex function is greater than `⊥` at an interior point of its domain, it is greater
than `⊥` everywhere. -/
theorem ConvexFun.bot_lt_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) (hbot : ⊥ < f x) (y : E) : ⊥ < f y :=
  bot_lt_iff_ne_bot.2 fun hy ↦ hbot.ne' (hf.eq_bot_of_mem_interior hy hx)

/-- On a convex set `s` inside the domain where `f > ⊥`, the real part of a convex `f` is convex
in the sense of Mathlib's `ConvexOn`. -/
theorem ConvexFun.convexOn_toReal (hf : ConvexFun f) {s : Set E} (hs : Convex ℝ s)
    (hsd : s ⊆ effectiveDomain f) (hsb : ∀ y ∈ s, ⊥ < f y) :
    ConvexOn ℝ s (fun y ↦ (f y).toReal) := by
  have hfs : ∀ y ∈ s, f y = ((f y).toReal : EReal) := fun y hy ↦
    (EReal.coe_toReal (mem_effectiveDomain.1 (hsd hy)).ne (hsb y hy).ne').symm
  rw [← convexFun_coe_add_convexIndicator_iff, ConvexFun, epigraph_coe_add_convexIndicator]
  have heq : {p : E × ℝ | p.1 ∈ s ∧ (f p.1).toReal ≤ p.2} = epigraph f ∩ s ×ˢ univ := by
    ext ⟨y, t⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_epigraph, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨hy, ht⟩
      exact ⟨by rw [hfs y hy]; exact EReal.coe_le_coe_iff.2 ht, hy⟩
    · rintro ⟨ht, hy⟩
      rw [hfs y hy] at ht
      exact ⟨hy, EReal.coe_le_coe_iff.1 ht⟩
  rw [heq]
  exact hf.inter (hs.prod convex_univ)

/-- A convex function that is bounded above near `x` is continuous at `x`
[BC, Theorem 8.38][BC] (there for proper `f` on a Hilbert space). If `f x = ⊥`, then `f` is `⊥`
near `x` (`ConvexAnalysis.ConvexFun.eq_bot_of_mem_interior`). -/
theorem ConvexFun.continuousAt_of_eventually_le (hf : ConvexFun f) {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) : ContinuousAt f x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hM
  set s := Metric.ball x δ with hs
  have hsdom : s ⊆ effectiveDomain f := fun y hy ↦ (hball hy).trans_lt (EReal.coe_lt_top M)
  have hxint : x ∈ interior (effectiveDomain f) :=
    interior_mono hsdom (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hδ)
  rcases eq_bot_or_bot_lt (f x) with hbot | hbot
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
    rw [hbot, hf.eq_bot_of_mem_interior hbot hy]
  have hsb : ∀ y ∈ s, ⊥ < f y := fun y _ ↦ hf.bot_lt_of_mem_interior hxint hbot y
  have hfs : ∀ y ∈ s, f y = ((f y).toReal : EReal) := fun y hy ↦
    (EReal.coe_toReal (hsdom hy).ne (hsb y hy).ne').symm
  have hconv := hf.convexOn_toReal (convex_ball x δ) hsdom hsb
  have hxs : s ∈ 𝓝 x := Metric.ball_mem_nhds x hδ
  have hbdd : (𝓝 x).IsBoundedUnder (· ≤ ·) (fun y ↦ (f y).toReal) := by
    refine ⟨M, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [hxs] with y hy
    have := hball hy
    rw [hfs y hy] at this
    exact EReal.coe_le_coe_iff.1 this
  have h42 := (hconv.continuousOn_tfae Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩).out 4 2
  have hcont : ContinuousOn (fun y ↦ (f y).toReal) s := h42.1 ⟨x, Metric.mem_ball_self hδ, hbdd⟩
  have hca : ContinuousAt (fun y ↦ (((f y).toReal : ℝ) : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp (hcont.continuousAt hxs)
  refine hca.congr ?_
  filter_upwards [hxs] with y hy
  exact (hfs y hy).symm

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In finite dimension, a convex function is bounded above near every interior point of its
domain; this follows from the continuity of [R, Theorem 10.1][R]. No properness is needed: if `f`
is `⊥` somewhere, it is `⊥` on the interior of its domain. -/
theorem ConvexFun.exists_eventually_le_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  have hxs : interior (effectiveDomain f) ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  by_cases hb : ∃ z, f z = ⊥
  · obtain ⟨z, hz⟩ := hb
    refine ⟨0, ?_⟩
    filter_upwards [hxs] with y hy
    rw [hf.eq_bot_of_mem_interior hz hy]
    exact bot_le
  have hsb : ∀ y, ⊥ < f y := fun y ↦ bot_lt_iff_ne_bot.2 fun h ↦ hb ⟨y, h⟩
  have hconv := hf.convexOn_toReal hf.convex_effectiveDomain.interior interior_subset
    (fun y _ ↦ hsb y)
  have hcont := (hconv.continuousOn isOpen_interior).continuousAt hxs
  refine ⟨(f x).toReal + 1, ?_⟩
  filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one _)), hxs] with y hy hys
  rw [← EReal.coe_toReal (mem_effectiveDomain.1 (interior_subset hys)).ne (hsb y).ne']
  exact EReal.coe_le_coe_iff.2 hy.le

/-- In finite dimension, a convex function is continuous at every interior point of its domain.
[R, Theorem 10.1][R] states this for the relative interior; like it, no properness is needed (a
convex function that takes the value `⊥` is `⊥` on the interior of its domain). -/
theorem ConvexFun.continuousAt_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) : ContinuousAt f x := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hx
  exact hf.continuousAt_of_eventually_le hM

/-- In finite dimension a convex function is upper semicontinuous at every interior point of its
domain. -/
theorem ConvexFun.upperSemicontinuousAt_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) : UpperSemicontinuousAt f x :=
  (hf.continuousAt_of_mem_interior hx).upperSemicontinuousAt

end FiniteDimensional

end ConvexAnalysis
