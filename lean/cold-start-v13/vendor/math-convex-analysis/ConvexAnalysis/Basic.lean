/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extended real valued functions

Functions of convex analysis take values in `EReal = [-∞, +∞]` (see `DESIGN.md`). This file
defines the basic notions for `f : E → EReal` on a real vector space `E`: the effective domain,
proper functions, the epigraph, convexity through the epigraph, and the indicator function, with
the bridges to Mathlib's `ConvexOn`.

## Main definitions

* `ConvexAnalysis.effectiveDomain f`: the points where `f < ⊤`.
* `ConvexAnalysis.IsProper f`: `f` never takes the value `⊥` and is somewhere less than `⊤`.
* `ConvexAnalysis.epigraph f`: the set `{(x, t) : E × ℝ | f x ≤ t}`.
* `ConvexAnalysis.ConvexFun f`: the epigraph of `f` is convex.
* `ConvexAnalysis.convexIndicator C`: the indicator function of convex analysis, `0` on `C` and
  `⊤` outside `C`.

## Main statements

* `ConvexAnalysis.convexFun_coe_iff`: for a real valued `f`, `ConvexFun` agrees with Mathlib's
  `ConvexOn ℝ univ f`.
* `ConvexAnalysis.convexFun_coe_add_convexIndicator_iff`: `f + ι_s` is convex iff `f` is convex on
  `s` in the sense of Mathlib's `ConvexOn ℝ s f`.
* `ConvexAnalysis.ConvexFun.convex_effectiveDomain`: the domain of a convex function is convex.
* `ConvexAnalysis.ConvexFun.add`: the sum of two convex functions is convex if one of them never
  takes the value `⊥`; `ConvexAnalysis.ConvexFun.sum` for finite sums of such functions.
* `ConvexAnalysis.ConvexFun.iSup`: a pointwise supremum of convex functions is convex.
* `ConvexAnalysis.ConvexFun.apply_add_smul_lt_of_lt`: monotone difference quotients along a ray.
* `ConvexAnalysis.ConvexFun.const_mul`, `ConvexAnalysis.IsProper.const_mul`,
  `ConvexAnalysis.lowerSemicontinuous_const_mul`: multiples `x ↦ (c : EReal) * f x`, with the
  order isomorphism `ConvexAnalysis.mulOrderIso` of `EReal`.
* `ConvexAnalysis.mem_interior_epigraph_of_eventually_le` and
  `ConvexAnalysis.lt_of_mem_interior_epigraph`: the interior of the epigraph, as used in
  separation arguments.
* `ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph`: `f` is lower semicontinuous iff its
  epigraph in `E × ℝ` is closed. It is `protected`, since Mathlib has a root lemma of the same name
  for the epigraph with heights in `EReal`.
* `ConvexAnalysis.ConvexFun.eq_bot_of_lowerSemicontinuous`: a lower semicontinuous convex function
  that takes the value `⊥` somewhere is `⊥` on its domain; so it is proper as soon as it has one
  finite value (`ConvexAnalysis.ConvexFun.isProper_of_lowerSemicontinuous`).
* `ConvexAnalysis.convexFun_convexIndicator_iff`: the indicator of `C` is convex iff `C` is convex.
* `ConvexAnalysis.lowerSemicontinuous_convexIndicator_iff`: the indicator of `C` is lower
  semicontinuous iff `C` is closed.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 1, 8 and 9.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 4.

## Tags

extended real valued function, effective domain, proper function, epigraph, convex function,
indicator function, lower semicontinuity
-/

@[expose] public section

open Set

namespace ConvexAnalysis

section Order

variable {α : Type*}

/-- The effective domain of `f`: the points where `f` takes a value less than `⊤`. -/
def effectiveDomain (f : α → EReal) : Set α := {x | f x < ⊤}

/-- Membership in the effective domain: `f x < ⊤`. -/
@[simp]
theorem mem_effectiveDomain {f : α → EReal} {x : α} : x ∈ effectiveDomain f ↔ f x < ⊤ :=
  Iff.rfl

/-- A function is proper if it never takes the value `⊥` and its effective domain is
nonempty. -/
@[mk_iff]
structure IsProper (f : α → EReal) : Prop where
  /-- The function is everywhere greater than `⊥`. -/
  bot_lt : ∀ x, ⊥ < f x
  /-- The function takes a value less than `⊤` somewhere. -/
  nonempty_effectiveDomain : (effectiveDomain f).Nonempty

/-- `f` is proper iff it never takes the value `⊥` and is less than `⊤` somewhere. -/
add_decl_doc isProper_iff

/-- A proper function never takes the value `⊥`. -/
theorem IsProper.ne_bot {f : α → EReal} (hf : IsProper f) (x : α) : f x ≠ ⊥ :=
  (hf.bot_lt x).ne'

/-- The epigraph of `f`: the points `(x, t)` of `α × ℝ` with `f x ≤ t`. Only real heights `t` are
used, as in [R, Section 4][R]. -/
def epigraph (f : α → EReal) : Set (α × ℝ) := {p | f p.1 ≤ p.2}

/-- Membership in the epigraph: `(x, t) ∈ epigraph f` iff `f x ≤ t`. -/
@[simp]
theorem mem_epigraph {f : α → EReal} {p : α × ℝ} : p ∈ epigraph f ↔ f p.1 ≤ p.2 :=
  Iff.rfl

/-- A point is in the effective domain iff `f` is below some real number there. -/
theorem mem_effectiveDomain_iff_exists_le {f : α → EReal} {x : α} :
    x ∈ effectiveDomain f ↔ ∃ t : ℝ, f x ≤ t := by
  rw [mem_effectiveDomain]
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.1 h
    exact ⟨t, ht.le⟩
  · rintro ⟨t, ht⟩
    exact ht.trans_lt (EReal.coe_lt_top t)

/-- The effective domain is the projection of the epigraph. -/
theorem effectiveDomain_eq_image_epigraph (f : α → EReal) :
    effectiveDomain f = Prod.fst '' epigraph f := by
  ext x
  rw [mem_effectiveDomain_iff_exists_le]
  simp

/-- The epigraph of a real valued function, seen as an `EReal` valued function. -/
theorem epigraph_coe (f : α → ℝ) :
    epigraph (fun x ↦ (f x : EReal)) = {p : α × ℝ | f p.1 ≤ p.2} := by
  ext p
  simp [EReal.coe_le_coe_iff]

/-- Minimizers of `f + g` for a real valued `f` and a proper `g`: `z` minimizes `f + g` iff
`g z = s` is finite and `f z + s ≤ f w + r` whenever `g w = r` is finite. This is the form in
which minimizers of `f + g` appear in `proxGradStep_inv_eq_self_iff` and in the convergence
results for the forward–backward method. -/
theorem IsProper.isMinOn_coe_add_iff {f : α → ℝ} {g : α → EReal} (hg : IsProper g) {z : α} :
    IsMinOn (fun x ↦ (f x : EReal) + g x) univ z ↔
      ∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r := by
  rw [isMinOn_univ_iff]
  constructor
  · intro h
    obtain ⟨w₀, hw₀⟩ := hg.nonempty_effectiveDomain
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, g w₀ = r := ⟨_, (EReal.coe_toReal hw₀.ne (hg.ne_bot w₀)).symm⟩
    have hz : g z ≠ ⊤ := fun htop ↦ by
      have h1 := h w₀
      rw [htop, EReal.coe_add_top, hr₀, ← EReal.coe_add, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    obtain ⟨s, hs⟩ : ∃ s : ℝ, g z = s := ⟨_, (EReal.coe_toReal hz (hg.ne_bot z)).symm⟩
    refine ⟨s, hs, fun w r hw ↦ ?_⟩
    have h1 := h w
    rwa [hs, hw, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  · rintro ⟨s, hs, hmin⟩ w
    rcases eq_or_ne (g w) ⊤ with htop | hw
    · rw [htop, EReal.coe_add_top]
      exact le_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g w = r := ⟨_, (EReal.coe_toReal hw (hg.ne_bot w)).symm⟩
    rw [hs, hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hmin w r hr

end Order

section Scaling

/-! Multiples `x ↦ (c : EReal) * f x` of `f : α → EReal`, written with multiplication since
`EReal` has no scalar multiplication by reals. Mathlib's `EReal` has `0 * ⊤ = 0 * ⊥ = 0`, so the
multiple with `c = 0` is the zero function, the convention `0 · ∞ = 0` of [R, Section 4][R]; it is
not the indicator of `dom f`. -/

/-- Multiplication by a positive real number, as an order isomorphism of `EReal`. Mathlib has no
such lemma; a candidate for `Mathlib/Data/EReal/Inv.lean`. -/
noncomputable def mulOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal :=
  Equiv.toOrderIso
    { toFun := fun a ↦ (c : EReal) * a
      invFun := fun a ↦ ((c⁻¹ : ℝ) : EReal) * a
      left_inv := fun a ↦ by
        simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
      right_inv := fun a ↦ by
        simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one,
          one_mul] }
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le))
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_nonneg.2 hc.le)))

/-- The order isomorphism `mulOrderIso hc` is the multiplication by `c`. -/
@[simp]
theorem mulOrderIso_apply {c : ℝ} (hc : 0 < c) (a : EReal) : mulOrderIso hc a = c * a :=
  rfl

/-- Multiplication by a positive real number preserves and reflects `≤`. -/
theorem coe_mul_le_coe_mul_iff {c : ℝ} (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a ≤ c * b ↔ a ≤ b :=
  (mulOrderIso hc).le_iff_le

/-- Multiplication by a positive real number preserves and reflects `<`. -/
theorem coe_mul_lt_coe_mul_iff {c : ℝ} (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a < c * b ↔ a < b :=
  (mulOrderIso hc).lt_iff_lt

/-- Addition of a real number on the right, as an order isomorphism of `EReal`. Mathlib has no
such lemma; a candidate for `Mathlib/Data/EReal/Operations.lean`. -/
noncomputable def addOrderIso (c : ℝ) : EReal ≃o EReal :=
  Equiv.toOrderIso
    { toFun := fun a ↦ a + c
      invFun := fun a ↦ a - c
      left_inv := fun _ ↦ EReal.add_sub_cancel_right
      right_inv := fun _ ↦ EReal.sub_add_cancel }
    (fun _ _ h ↦ add_le_add_left h _) (fun _ _ h ↦ EReal.sub_le_sub h le_rfl)

/-- The order isomorphism `addOrderIso c` is the addition of `c`. -/
@[simp]
theorem addOrderIso_apply (c : ℝ) (a : EReal) : addOrderIso c a = a + c :=
  rfl

/-- Adding a real number commutes with suprema in `EReal`. -/
theorem ereal_iSup_add_coe {ι : Sort*} (a : ι → EReal) (c : ℝ) :
    (⨆ i, a i) + c = ⨆ i, (a i + c) :=
  (addOrderIso c).map_iSup a

/-- A sum of two `EReal`s that is real has real summands. -/
theorem ereal_exists_coe_of_add_eq_coe {a b : EReal} {r : ℝ} (h : a + b = r) :
    ∃ a' b' : ℝ, a = a' ∧ b = b' := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

/-- For `c > 0`, `c * a < ⊤` iff `a < ⊤`. -/
theorem coe_mul_lt_top_iff {c : ℝ} (hc : 0 < c) {a : EReal} : (c : EReal) * a < ⊤ ↔ a < ⊤ := by
  conv_lhs => rw [← EReal.coe_mul_top_of_pos hc]
  exact coe_mul_lt_coe_mul_iff hc

/-- For `c > 0`, `⊥ < c * a` iff `⊥ < a`. -/
theorem bot_lt_coe_mul_iff {c : ℝ} (hc : 0 < c) {a : EReal} : ⊥ < (c : EReal) * a ↔ ⊥ < a := by
  conv_lhs => rw [← EReal.coe_mul_bot_of_pos hc]
  exact coe_mul_lt_coe_mul_iff hc

/-- Multiplying an `EReal` valued function by a constant `γ > 0` does not change its
minimizers. -/
theorem isMinOn_const_mul_iff {γ : ℝ} {α : Type*} {φ : α → EReal} (hγ : 0 < γ) {s : Set α}
    {z : α} : IsMinOn (fun w ↦ (γ : EReal) * φ w) s z ↔ IsMinOn φ s z := by
  simp only [isMinOn_iff, coe_mul_le_coe_mul_iff hγ]

variable {α : Type*} {f : α → EReal} {c : ℝ}

/-- A positive multiple `c f` has the same effective domain as `f`. -/
theorem effectiveDomain_const_mul (hc : 0 < c) :
    effectiveDomain (fun x ↦ (c : EReal) * f x) = effectiveDomain f := by
  ext x
  exact coe_mul_lt_top_iff hc

/-- A positive multiple of a proper function is proper. -/
theorem IsProper.const_mul (hf : IsProper f) (hc : 0 < c) :
    IsProper (fun x ↦ (c : EReal) * f x) :=
  ⟨fun x ↦ (bot_lt_coe_mul_iff hc).2 (hf.bot_lt x),
    (effectiveDomain_const_mul hc).symm ▸ hf.nonempty_effectiveDomain⟩

/-- The epigraph of `c * f` is the preimage of the epigraph of `f` under `(x, t) ↦ (x, t / c)`. -/
theorem epigraph_const_mul (hc : 0 < c) :
    epigraph (fun x ↦ (c : EReal) * f x) = (fun p : α × ℝ ↦ (p.1, c⁻¹ * p.2)) ⁻¹' epigraph f := by
  ext ⟨x, t⟩
  simp only [mem_epigraph, mem_preimage]
  conv_rhs => rw [← coe_mul_le_coe_mul_iff hc, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']

end Scaling

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A function `f : E → EReal` is convex if its epigraph is a convex subset of `E × ℝ`
[R, Section 4][R], [BC, Definition 8.1][BC]. -/
def ConvexFun (f : E → EReal) : Prop := Convex ℝ (epigraph f)

/-- For a real valued function, `ConvexFun` is Mathlib's `ConvexOn ℝ univ`. -/
theorem convexFun_coe_iff {f : E → ℝ} :
    ConvexFun (fun x ↦ (f x : EReal)) ↔ ConvexOn ℝ univ f := by
  rw [ConvexFun, epigraph_coe, convexOn_iff_convex_epigraph]
  simp only [mem_univ, true_and]

/-- The zero function is convex. -/
theorem convexFun_zero : ConvexFun (0 : E → EReal) := by
  have h0 : (0 : E → EReal) = fun _ ↦ ((0 : ℝ) : EReal) := by
    ext
    simp
  rw [h0, convexFun_coe_iff]
  exact convexOn_const 0 convex_univ

/-- The constant function `⊤` is convex: its epigraph is empty. -/
theorem convexFun_top : ConvexFun (fun _ : E ↦ (⊤ : EReal)) := by
  have h : epigraph (fun _ : E ↦ (⊤ : EReal)) = ∅ := by
    ext p
    simp [mem_epigraph]
  rw [ConvexFun, h]
  exact convex_empty

/-- The constant function `⊥` is convex: its epigraph is everything. -/
theorem convexFun_bot : ConvexFun (fun _ : E ↦ (⊥ : EReal)) := by
  have h : epigraph (fun _ : E ↦ (⊥ : EReal)) = univ := by
    ext p
    simp [mem_epigraph]
  rw [ConvexFun, h]
  exact convex_univ

/-- Composition with a linear map preserves convexity: the epigraph of `f ∘ A` is the preimage of
the epigraph of `f` under `A × id`. -/
theorem ConvexFun.comp_linearMap {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → EReal}
    (hf : ConvexFun f) (A : E →ₗ[ℝ] F) : ConvexFun (f ∘ A) :=
  hf.linear_preimage (A.prodMap LinearMap.id)

/-- The convexity inequality, for real upper bounds `t ≥ f x` and `s ≥ f y`. -/
theorem ConvexFun.apply_smul_add_smul_le {f : E → EReal} (hf : ConvexFun f) {x y : E} {t s : ℝ}
    (hx : f x ≤ t) (hy : f y ≤ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ ((a * t + b * s : ℝ) : EReal) := by
  have h := hf (x := (x, t)) (y := (y, s)) hx hy ha hb hab
  simpa using h

/-- A nonnegative multiple of a convex function is convex. For `c = 0` the multiple is the zero
function (see the section on scaling). -/
theorem ConvexFun.const_mul {f : E → EReal} (hf : ConvexFun f) {c : ℝ} (hc : 0 ≤ c) :
    ConvexFun (fun x ↦ (c : EReal) * f x) := by
  rcases hc.eq_or_lt with rfl | hc
  · have h0 : (fun x ↦ ((0 : ℝ) : EReal) * f x) = 0 := by
      ext
      simp
    rw [h0]
    exact convexFun_zero
  · rw [ConvexFun, epigraph_const_mul hc]
    exact hf.linear_preimage ((LinearMap.fst ℝ E ℝ).prod (c⁻¹ • LinearMap.snd ℝ E ℝ))

/-- For `c > 0`, the multiple `c f` is convex iff `f` is convex. -/
theorem convexFun_const_mul_iff {f : E → EReal} {c : ℝ} (hc : 0 < c) :
    ConvexFun (fun x ↦ (c : EReal) * f x) ↔ ConvexFun f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul hc.le⟩
  have h' := h.const_mul (inv_nonneg.2 hc.le)
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
    using h'

/-- If `f x = ⊥` and `f y < ⊤`, a convex `f` is `⊥` at every convex combination `a • x + b • y`
with `a > 0` (and `b ≥ 0`, `a + b = 1`). -/
theorem ConvexFun.apply_smul_add_smul_eq_bot {f : E → EReal} (hf : ConvexFun f) {x y : E}
    (hx : f x = ⊥) (hy : f y < ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) = ⊥ := by
  obtain ⟨s, hs⟩ := mem_effectiveDomain_iff_exists_le.1 hy
  rw [EReal.eq_bot_iff_forall_lt]
  intro M
  have h := hf.apply_smul_add_smul_le (t := (M - 1 - b * s) / a) (by rw [hx]; exact bot_le) hs
    ha.le hb hab
  refine h.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  have e : a * ((M - 1 - b * s) / a) = M - 1 - b * s := by field_simp
  linarith

/-- Along a ray, a convex function lies below the chord: if `f x = r` and
`f (x + t • d) < r + t α`, then `f (x + s • d) < r + s α` for `0 < s ≤ t`. In other words, the
difference quotients `(f (x + t • d) - f x) / t` are monotone in `t`. -/
theorem ConvexFun.apply_add_smul_lt_of_lt {f : E → EReal} (hf : ConvexFun f) {x d : E}
    {r α s t : ℝ} (hx : f x = r) (hs : 0 < s) (hst : s ≤ t)
    (ht : f (x + t • d) < ((r + t * α : ℝ) : EReal)) :
    f (x + s • d) < ((r + s * α : ℝ) : EReal) := by
  have ht0 : 0 < t := hs.trans_le hst
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 ht
  have hc2' : c < r + t * α := EReal.coe_lt_coe_iff.1 hc2
  have hl : 0 < s / t := div_pos hs ht0
  have hl1 : s / t ≤ 1 := (div_le_one ht0).2 hst
  have hconv := hf.apply_smul_add_smul_le (x := x) (y := x + t • d) hx.le hc1.le
    (sub_nonneg.2 hl1) hl.le (sub_add_cancel 1 (s / t))
  have hpt : (1 - s / t) • x + (s / t) • (x + t • d) = x + s • d := by
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht0.ne', ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul]
  rw [hpt] at hconv
  refine hconv.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  have h3 : s / t * c < s / t * (r + t * α) := mul_lt_mul_of_pos_left hc2' hl
  have h4 : s / t * (r + t * α) = s / t * r + s * α := by
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ s ht0.ne']
  linarith

open Filter Topology in
/-- For a convex `f`, the inequality `f x + t α ≤ f (x + t • d)` for small `t > 0` implies it for
all `t > 0`. -/
theorem ConvexFun.forall_le_of_eventually_le {f : E → EReal} (hf : ConvexFun f) {x d : E}
    {r α : ℝ} (hx : f x = r)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), f x + ((t * α : ℝ) : EReal) ≤ f (x + t • d)) :
    ∀ t : ℝ, 0 < t → f x + ((t * α : ℝ) : EReal) ≤ f (x + t • d) := by
  intro t ht
  by_contra hlt
  rw [not_le, hx, ← EReal.coe_add] at hlt
  obtain ⟨s, hs, hs0, hst⟩ := (hd.and (Ioc_mem_nhdsGT ht)).exists
  have := hf.apply_add_smul_lt_of_lt hx hs0 hst hlt
  rw [hx, ← EReal.coe_add] at hs
  exact (not_le.2 this) hs

/-- A pointwise supremum of convex functions is convex: its epigraph is the intersection of the
epigraphs. -/
theorem ConvexFun.iSup {ι : Sort*} {f : ι → E → EReal} (hf : ∀ i, ConvexFun (f i)) :
    ConvexFun (fun y ↦ ⨆ i, f i y) := by
  have h : epigraph (fun y ↦ ⨆ i, f i y) = ⋂ i, epigraph (f i) := by
    ext p
    simp [mem_epigraph]
  rw [ConvexFun, h]
  exact convex_iInter hf

/-- The sum of two convex functions is convex if the first one never takes the value `⊥`; see
`ConvexFun.add_of_bot_lt_right` for the second. Some such hypothesis is needed, since
`⊥ + ⊤ = ⊥` in `EReal` (`DESIGN.md`, section 3). -/
theorem ConvexFun.add {f g : E → EReal} (hf : ConvexFun f) (hg : ConvexFun g)
    (hbot : ∀ x, ⊥ < f x) : ConvexFun (f + g) := by
  rintro ⟨x, t⟩ hx ⟨y, s⟩ hy a b ha hb hab
  simp only [mem_epigraph, Pi.add_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  -- `g < ⊤` where `f + g` is below a real number, since `f > ⊥`
  have hlt : ∀ z (r : ℝ), f z + g z ≤ r → g z < ⊤ := by
    intro z r h
    refine lt_top_iff_ne_top.2 fun hz ↦ ?_
    rw [hz, EReal.add_top_of_ne_bot (hbot z).ne'] at h
    exact (EReal.coe_lt_top r).not_ge h
  by_cases hgx : g x = ⊥
  · rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      subst hab
      simpa using hy
    · rw [hg.apply_smul_add_smul_eq_bot hgx (hlt y s hy) ha hb hab, EReal.add_bot]
      exact bot_le
  by_cases hgy : g y = ⊥
  · rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab
      subst hab
      simpa using hx
    · rw [add_comm (a • x), hg.apply_smul_add_smul_eq_bot hgy (hlt x t hx) hb ha (by linarith),
        EReal.add_bot]
      exact bot_le
  -- all four values are finite
  have hflt : ∀ z (r : ℝ), g z ≠ ⊥ → f z + g z ≤ r → f z < ⊤ := by
    intro z r hz h
    refine lt_top_iff_ne_top.2 fun hfz ↦ ?_
    rw [hfz, EReal.top_add_of_ne_bot hz] at h
    exact (EReal.coe_lt_top r).not_ge h
  have hr1 : f x = (f x).toReal := (EReal.coe_toReal (hflt x t hgx hx).ne (hbot x).ne').symm
  have hr2 : g x = (g x).toReal := (EReal.coe_toReal (hlt x t hx).ne hgx).symm
  have hq1 : f y = (f y).toReal := (EReal.coe_toReal (hflt y s hgy hy).ne (hbot y).ne').symm
  have hq2 : g y = (g y).toReal := (EReal.coe_toReal (hlt y s hy).ne hgy).symm
  have h1 := hf.apply_smul_add_smul_le hr1.le hq1.le ha hb hab
  have h2 := hg.apply_smul_add_smul_le hr2.le hq2.le ha hb hab
  rw [hr1, hr2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
  rw [hq1, hq2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
  have h3 := mul_le_mul_of_nonneg_left hx ha
  have h4 := mul_le_mul_of_nonneg_left hy hb
  calc f (a • x + b • y) + g (a • x + b • y)
      ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) +
        ((a * (g x).toReal + b * (g y).toReal : ℝ) : EReal) := add_le_add h1 h2
    _ = ((a * (f x).toReal + b * (f y).toReal + (a * (g x).toReal + b * (g y).toReal) : ℝ) :
        EReal) := (EReal.coe_add _ _).symm
    _ ≤ ((a * t + b * s : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)

/-- The sum of two convex functions is convex if the second one never takes the value `⊥`. -/
theorem ConvexFun.add_of_bot_lt_right {f g : E → EReal} (hf : ConvexFun f) (hg : ConvexFun g)
    (hbot : ∀ x, ⊥ < g x) : ConvexFun (f + g) := by
  rw [add_comm]
  exact hg.add hf hbot

/-- A finite sum of convex functions that never take the value `⊥` is convex. -/
theorem ConvexFun.sum {ι : Type*} {s : Finset ι} {f : ι → E → EReal}
    (hf : ∀ i ∈ s, ConvexFun (f i)) (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) :
    ConvexFun (∑ i ∈ s, f i) :=
  (Finset.sum_induction f (fun φ ↦ ConvexFun φ ∧ ∀ x, ⊥ < φ x)
    (fun _ _ hφ hψ ↦ ⟨hφ.1.add hψ.1 hφ.2, fun x ↦ EReal.bot_lt_add_iff.2 ⟨hφ.2 x, hψ.2 x⟩⟩)
    ⟨convexFun_zero, fun _ ↦ EReal.bot_lt_zero⟩ fun i hi ↦ ⟨hf i hi, hbot i hi⟩).1

/-- The effective domain of a convex function is convex. -/
theorem ConvexFun.convex_effectiveDomain {f : E → EReal} (hf : ConvexFun f) :
    Convex ℝ (effectiveDomain f) := by
  rw [effectiveDomain_eq_image_epigraph]
  exact hf.linear_image (LinearMap.fst ℝ E ℝ)

/-- The sublevel sets `{x | f x ≤ t}`, `t : ℝ`, of a convex function are convex. -/
theorem ConvexFun.convex_setOf_le_coe {f : E → EReal} (hf : ConvexFun f) (t : ℝ) :
    Convex ℝ {x | f x ≤ t} := by
  intro x hx y hy a b ha hb hab
  have h := hf (show (x, t) ∈ epigraph f from hx) (show (y, t) ∈ epigraph f from hy) ha hb hab
  simp only [mem_epigraph, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
  rwa [← add_mul, hab, one_mul] at h

end Convex

section Topology

variable {α : Type*} [TopologicalSpace α]

/-- `f` is lower semicontinuous iff its epigraph in `α × ℝ` is closed [BC, Lemma 1.24][BC]. -/
protected theorem lowerSemicontinuous_iff_isClosed_epigraph {f : α → EReal} :
    LowerSemicontinuous f ↔ IsClosed (epigraph f) := by
  refine ⟨fun hf ↦ (_root_.lowerSemicontinuous_iff_isClosed_epigraph.1 hf).preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)), fun h ↦ ?_⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  -- sublevel sets at real heights are slices of the epigraph
  have hreal : ∀ t : ℝ, IsClosed (f ⁻¹' Iic (t : EReal)) := fun t ↦
    h.preimage (continuous_id.prodMk continuous_const : Continuous fun x : α ↦ (x, t))
  intro y
  induction y with
  | bot =>
    have : f ⁻¹' Iic (⊥ : EReal) = ⋂ t : ℝ, f ⁻¹' Iic (t : EReal) := by
      ext x
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter]
      exact ⟨fun hx t ↦ by simp [hx], fun hx ↦ (EReal.eq_bot_iff_forall_lt _).2 fun t ↦
        (hx (t - 1)).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))⟩
    rw [this]
    exact isClosed_iInter hreal
  | coe t => exact hreal t
  | top => simp

open Filter Topology in
/-- A function that is upper semicontinuous at a point of its domain is bounded above by a real
number near that point. -/
theorem exists_eventually_le_of_upperSemicontinuousAt {f : α → EReal} {x : α}
    (hf : UpperSemicontinuousAt f x) (hx : x ∈ effectiveDomain f) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  obtain ⟨M, hM, -⟩ := EReal.lt_iff_exists_real_btwn.1 (mem_effectiveDomain.1 hx)
  exact ⟨M, (hf M hM).mono fun y hy ↦ hy.le⟩

open Filter Topology in
/-- If `f ≤ M` near `x` and `M < t`, then `(x, t)` is an interior point of the epigraph. -/
theorem mem_interior_epigraph_of_eventually_le {f : α → EReal} {x : α} {M t : ℝ}
    (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (ht : M < t) : ((x, t) : α × ℝ) ∈ interior (epigraph f) := by
  rw [mem_interior_iff_mem_nhds]
  have hprod : {y | f y ≤ (M : EReal)} ×ˢ Ioi M ∈ 𝓝 ((x, t) : α × ℝ) :=
    prod_mem_nhds hM (Ioi_mem_nhds ht)
  refine mem_of_superset hprod ?_
  rintro ⟨y, s⟩ ⟨hy, hs⟩
  exact le_trans (show f y ≤ (M : EReal) from hy) (EReal.coe_le_coe_iff.2 (le_of_lt hs))

open Filter Topology in
/-- At an interior point `p` of the epigraph, `f p.1 < p.2`. -/
theorem lt_of_mem_interior_epigraph {f : α → EReal} {p : α × ℝ}
    (hp : p ∈ interior (epigraph f)) : f p.1 < p.2 := by
  rw [mem_interior_iff_mem_nhds] at hp
  have h : ∀ᶠ t in 𝓝 p.2, ((p.1, t) : α × ℝ) ∈ epigraph f :=
    (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds (by simpa using hp)
  obtain ⟨t, ht, htp⟩ := h.exists_lt
  exact lt_of_le_of_lt (show f p.1 ≤ (t : EReal) from htp) (EReal.coe_lt_coe_iff.2 ht)

/-- A nonnegative multiple of a lower semicontinuous function is lower semicontinuous. -/
theorem lowerSemicontinuous_const_mul {f : α → EReal} (hf : LowerSemicontinuous f) {c : ℝ}
    (hc : 0 ≤ c) : LowerSemicontinuous fun x ↦ (c : EReal) * f x := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using lowerSemicontinuous_const (z := (0 : EReal)) (α := α)
  · exact (mulOrderIso hc).continuous.comp_lowerSemicontinuous hf (mulOrderIso hc).monotone

end Topology

section Bot

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {f : E → EReal}

/-- A lower semicontinuous convex function that takes the value `⊥` somewhere is `⊥` on its whole
domain: convexity spreads `⊥` along the segment `[y, z)` from a point `y` with `f y = ⊥` to a
point `z` of the domain (`ConvexFun.apply_smul_add_smul_eq_bot`), and lower semicontinuity at `z`
gives `f z = ⊥` [BC, Proposition 9.6][BC]. -/
theorem ConvexFun.eq_bot_of_lowerSemicontinuous (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    {y z : E} (hy : f y = ⊥) (hz : z ∈ effectiveDomain f) : f z = ⊥ := by
  have hc : Tendsto (fun t : ℝ ↦ (1 - t) • y + t • z) (𝓝[<] 1) (𝓝 z) := by
    have h : ContinuousAt (fun t : ℝ ↦ (1 - t) • y + t • z) 1 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : ∀ᶠ t in 𝓝[<] (1 : ℝ), f ((1 - t) • y + t • z) = ⊥ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hf.apply_smul_add_smul_eq_bot hy hz (sub_pos.2 ht.2) ht.1.le (sub_add_cancel 1 t)
  by_contra hne
  obtain ⟨t, ht1, ht2⟩ :=
    ((hc.eventually (hlsc z ⊥ (bot_lt_iff_ne_bot.2 hne))).and hbot).exists
  rw [ht2] at ht1
  exact lt_irrefl _ ht1

/-- A lower semicontinuous convex function with one finite value never takes the value `⊥`
(`ConvexFun.eq_bot_of_lowerSemicontinuous`). -/
theorem ConvexFun.ne_bot_of_lowerSemicontinuous (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    {x : E} {r : ℝ} (hx : f x = r) (y : E) : f y ≠ ⊥ := fun hy ↦ by
  have h := hf.eq_bot_of_lowerSemicontinuous hlsc hy (z := x)
    (by rw [ConvexAnalysis.mem_effectiveDomain, hx]; exact EReal.coe_lt_top r)
  rw [hx] at h
  exact EReal.coe_ne_bot r h

/-- A lower semicontinuous convex function with one finite value is proper. -/
theorem ConvexFun.isProper_of_lowerSemicontinuous (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {x : E} {r : ℝ} (hx : f x = r) : IsProper f :=
  ⟨fun y ↦ bot_lt_iff_ne_bot.2 (hf.ne_bot_of_lowerSemicontinuous hlsc hx y), x,
    by rw [ConvexAnalysis.mem_effectiveDomain, hx]; exact EReal.coe_lt_top r⟩

end Bot

section Indicator

variable {E : Type*}

/-- The indicator function of convex analysis: `0` on `C` and `⊤` outside `C`. It is Mathlib's
`Set.indicator` of the complement with the constant `⊤`. -/
noncomputable def convexIndicator (C : Set E) : E → EReal := Cᶜ.indicator fun _ ↦ ⊤

/-- The indicator function of `C` is `0` on `C`. -/
@[simp]
theorem convexIndicator_of_mem {C : Set E} {x : E} (hx : x ∈ C) : convexIndicator C x = 0 := by
  simp [convexIndicator, hx]

/-- The indicator function of `C` is `⊤` outside `C`. -/
@[simp]
theorem convexIndicator_of_notMem {C : Set E} {x : E} (hx : x ∉ C) :
    convexIndicator C x = ⊤ := by
  simp [convexIndicator, hx]

/-- The indicator function of `C` at `x`: `0` if `x ∈ C`, and `⊤` otherwise. -/
theorem convexIndicator_apply (C : Set E) (x : E) [Decidable (x ∈ C)] :
    convexIndicator C x = if x ∈ C then 0 else ⊤ := by
  split_ifs with hx <;> simp [hx]

/-- The indicator function of the whole space is `0`. -/
@[simp]
theorem convexIndicator_univ : convexIndicator (univ : Set E) = 0 := by
  ext x
  simp

/-- The indicator function of the empty set is the constant `⊤`. -/
@[simp]
theorem convexIndicator_empty : convexIndicator (∅ : Set E) = ⊤ := by
  ext x
  simp

/-- The indicator of an intersection is the sum of the indicators: `ι_{C ∩ D} = ι_C + ι_D`. -/
theorem convexIndicator_inter (C D : Set E) :
    convexIndicator (C ∩ D) = convexIndicator C + convexIndicator D := by
  ext x
  by_cases hC : x ∈ C <;> by_cases hD : x ∈ D <;> simp [hC, hD]

/-- The epigraph of `ι_C` is `C × [0, ∞)`. -/
@[simp]
theorem epigraph_convexIndicator (C : Set E) :
    epigraph (convexIndicator C) = C ×ˢ Ici (0 : ℝ) := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ C
  · simp [hx, EReal.coe_nonneg]
  · simp [hx]

/-- The effective domain of `ι_C` is `C`. -/
@[simp]
theorem effectiveDomain_convexIndicator (C : Set E) : effectiveDomain (convexIndicator C) = C := by
  ext x
  by_cases hx : x ∈ C
  · simp [hx]
  · simp [hx]

/-- `ι_C` is proper iff `C` is nonempty. -/
theorem isProper_convexIndicator_iff {C : Set E} : IsProper (convexIndicator C) ↔ C.Nonempty := by
  refine ⟨fun h ↦ effectiveDomain_convexIndicator C ▸ h.nonempty_effectiveDomain, fun h ↦ ?_⟩
  refine ⟨fun x ↦ ?_, by simpa using h⟩
  by_cases hx : x ∈ C
  · simp [hx]
  · simp [hx]

/-- `ι_C` is convex iff `C` is convex. -/
theorem convexFun_convexIndicator_iff [AddCommGroup E] [Module ℝ E] {C : Set E} :
    ConvexFun (convexIndicator C) ↔ Convex ℝ C := by
  refine ⟨fun h ↦ effectiveDomain_convexIndicator C ▸ h.convex_effectiveDomain, fun h ↦ ?_⟩
  rw [ConvexFun, epigraph_convexIndicator]
  exact h.prod (convex_Ici 0)

open Filter Topology in
/-- The indicator of `C` is continuous at interior points of `C`, where it is locally `0`. -/
theorem continuousAt_convexIndicator_of_mem_interior [TopologicalSpace E] {C : Set E} {x : E}
    (hx : x ∈ interior C) : ContinuousAt (convexIndicator C) x := by
  have h : convexIndicator C =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hx) fun _ hy ↦ convexIndicator_of_mem hy
  exact continuousAt_const.congr h.symm

/-- `ι_C` is lower semicontinuous iff `C` is closed. -/
theorem lowerSemicontinuous_convexIndicator_iff [TopologicalSpace E] {C : Set E} :
    LowerSemicontinuous (convexIndicator C) ↔ IsClosed C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isOpen_compl.lowerSemicontinuous_indicator le_top⟩
  have h0 := h.isClosed_preimage 0
  convert h0 using 1
  ext x
  by_cases hx : x ∈ C
  · simp [hx]
  · simp [hx]

/-- The epigraph of `f + ι_s` for a real valued `f`: the points over `s` above the graph. -/
theorem epigraph_coe_add_convexIndicator (f : E → ℝ) (s : Set E) :
    epigraph ((fun x ↦ (f x : EReal)) + convexIndicator s) =
      {p : E × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ s
  · simp [hx, EReal.coe_le_coe_iff]
  · simp [hx]

/-- A real valued `f` is convex on `s` in the sense of Mathlib's `ConvexOn ℝ s f` iff `f + ι_s` is
convex. -/
theorem convexFun_coe_add_convexIndicator_iff [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    {s : Set E} : ConvexFun ((fun x ↦ (f x : EReal)) + convexIndicator s) ↔ ConvexOn ℝ s f := by
  rw [ConvexFun, epigraph_coe_add_convexIndicator, convexOn_iff_convex_epigraph]

/-- The lower semicontinuity bridge for `f + ι_s` with `s` closed: it is lower semicontinuous iff
`f` is lower semicontinuous on `s` in Mathlib's sense. -/
theorem lowerSemicontinuous_coe_add_convexIndicator_iff [TopologicalSpace E] {f : E → ℝ}
    {s : Set E} (hs : IsClosed s) :
    LowerSemicontinuous ((fun x ↦ (f x : EReal)) + convexIndicator s) ↔
      LowerSemicontinuousOn f s := by
  rw [ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph, epigraph_coe_add_convexIndicator,
    lowerSemicontinuousOn_iff_isClosed_epigraph hs]

end Indicator

end ConvexAnalysis
