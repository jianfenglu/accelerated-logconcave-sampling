/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Continuity
public import ConvexAnalysis.Subgradient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Existence and boundedness of subgradients

An extended valued function `f : H → EReal` that is bounded above near `x` has a bounded
subdifferential at `x`. If `f` is moreover convex and `f x > ⊥`, then `f` has a subgradient at `x`.
This holds in particular at a point of the domain where `f` is continuous, and, in finite
dimension, at every interior point of the domain of a convex function with `f x > ⊥`.

## Main statements

* `ConvexAnalysis.norm_le_of_mem_subdifferential`: if `f ≤ M` on the ball of radius `δ` around
  `x`, every subgradient at `x` has norm at most `(M - f x) / δ`. No convexity is needed.
* `ConvexAnalysis.isBounded_subdifferential_of_eventually_le`,
  `ConvexAnalysis.isBounded_subdifferential_of_upperSemicontinuousAt`,
  `ConvexAnalysis.ConvexFun.isBounded_subdifferential_of_mem_interior`: `∂f x` is bounded.
* `ConvexAnalysis.affine_le_of_forall_mem_epigraph_le`: a continuous linear functional on `H × ℝ`
  that is not vertical and bounded above on the epigraph gives an affine minorant;
  `ConvexAnalysis.hasSubgradientAt_of_forall_mem_epigraph_le`: if it is maximized over the
  epigraph at `(x, f x)`, a subgradient.
* `ConvexAnalysis.ConvexFun.exists_mem_subdifferential_le_inner_iff`: the **max formula**
  ([R, Theorem 23.4][R] on `ℝⁿ`). For a convex `f` with `f x > ⊥` that is bounded above near
  `x`, some `v ∈ ∂f x` has `⟪d, v⟫ ≥ α` iff `f x + t α ≤ f (x + t • d)` for all `t > 0`; so the
  largest `⟪d, v⟫` is the directional derivative (complete `H`); it is attained,
  `ConvexAnalysis.ConvexFun.exists_isMaxOn_inner`.
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_eventually_le`: a convex `f` with `f x > ⊥`
  that is bounded above near `x` has a subgradient at `x`, the case `d = 0` of the max formula.
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_continuousAt`: the same at a point of the
  domain where `f` is continuous; `ConvexAnalysis.nonempty_subdifferential_of_continuous` for a
  continuous convex `f : H → ℝ`.
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_mem_interior`: in finite dimension, at every
  interior point of the domain where `f x > ⊥`.

## Implementation notes

`ConvexFun.exists_separation_interior_epigraph` is the separation step shared by the max formula
and the sandwich theorem (`ConvexAnalysis.SumRule`): the interior of the epigraph, nonempty because
`f` is bounded above near `x₀`, is separated from a convex set `B` that meets `{x₀} × ℝ`
(Hahn–Banach); the inequality extends to the whole epigraph by
`closure (interior epi f) = closure (epi f)`, and the functional is not vertical because the
interior contains points `(x₀, t)` above `B`. The max formula takes for `B` the ray
`{(x + t • d, f x + t α) | t ≥ 0}`; for `d = 0` and `α = 0` the ray is the point `(x, f x)`. The
Riesz representation turns the functional into a vector of `H`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 8, 16 and 17.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorem 23.4.

## Tags

subgradient, existence of subgradients, max formula, directional derivative, Hahn–Banach
separation, epigraph
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {u x : H}

section Bounded

/-- **Bound on subgradients**: if `f ≤ M` on the ball of radius `δ` around `x`, every subgradient
of `f` at `x` has norm at most `(M - f x) / δ`. No convexity is needed. -/
theorem norm_le_of_mem_subdifferential {δ M : ℝ} (hδ : 0 < δ)
    (hM : ∀ y ∈ Metric.ball x δ, f y ≤ M) (hu : u ∈ subdifferential f x) :
    ‖u‖ ≤ (M - (f x).toReal) / δ := by
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  rw [hr, EReal.toReal_coe, le_div_iff₀ hδ]
  -- test the subgradient inequality at `x + (s / ‖u‖) • u` for `0 < s < δ`
  have key : ∀ s, 0 < s → s < δ → ‖u‖ * s ≤ M - r := by
    intro s hs hsδ
    rcases eq_or_ne u 0 with rfl | hu0
    · have := hM x (Metric.mem_ball_self hδ)
      rw [hr] at this
      simpa using EReal.coe_le_coe_iff.1 this
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set y := x + (s / ‖u‖) • u with hy
    have hyb : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
      exact hsδ
    have h := EReal.coe_le_coe_iff.1
      (((hasSubgradientAt_iff_of_eq_coe hr).1 hu y).trans (hM y hyb))
    have hin : ⟪y - x, u⟫_ℝ = s * ‖u‖ := by
      rw [hy, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [hin] at h
    linarith
  have hδc : δ ∈ closure (Ioo 0 δ) := by
    rw [closure_Ioo hδ.ne]
    exact ⟨hδ.le, le_rfl⟩
  exact closure_minimal (s := Ioo 0 δ) (fun s hs ↦ key s hs.1 hs.2)
    (isClosed_le (continuous_const.mul continuous_id) continuous_const) hδc

/-- If `f` is bounded above near `x`, then `∂f x` is bounded. -/
theorem isBounded_subdifferential_of_eventually_le {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) :
    Bornology.IsBounded (subdifferential f x) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hM
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨(M - (f x).toReal) / δ, fun u hu ↦ mem_closedBall_zero_iff.2
    (norm_le_of_mem_subdifferential hδ (fun y hy ↦ hball hy) hu)⟩

/-- If `f` is upper semicontinuous at `x` (for example continuous), then `∂f x` is bounded. -/
theorem isBounded_subdifferential_of_upperSemicontinuousAt (hf : UpperSemicontinuousAt f x) :
    Bornology.IsBounded (subdifferential f x) := by
  by_cases hx : x ∈ effectiveDomain f
  · obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hf hx
    exact isBounded_subdifferential_of_eventually_le hM
  · rw [subdifferential_eq_empty_of_eq_top (not_lt_top_iff.1 hx)]
    exact Bornology.isBounded_empty

/-- In finite dimension, `∂f x` is bounded at every interior point of the domain of a convex
function; one direction of the second part of [R, Theorem 23.4][R]. -/
theorem ConvexFun.isBounded_subdifferential_of_mem_interior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hx : x ∈ interior (effectiveDomain f)) :
    Bornology.IsBounded (subdifferential f x) := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hx
  exact isBounded_subdifferential_of_eventually_le hM

end Bounded

section Existence

/-- A continuous linear functional on `E × ℝ` is `(y, t) ↦ w y + t * α`, with `w = φ (·, 0)` and
`α = φ (0, 1)`; a special case of Mathlib's `ContinuousLinearMap.comp_inl_add_comp_inr`. -/
theorem strongDual_prod_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ (E × ℝ)) (y : E) (t : ℝ) :
    φ (y, t) = φ.comp (ContinuousLinearMap.inl ℝ E ℝ) y + t * φ ((0 : E), (1 : ℝ)) := by
  have : ((y, t) : E × ℝ) = (y, 0) + t • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, smul_eq_mul]
  simp

/-- **Non-vertical separation from the interior of an epigraph**: if a convex `f` is bounded
above near `x₀` and a convex set `B` meets `{x₀} × ℝ` but not `interior (epi f)`, then a
continuous linear functional `φ` with `φ (0, 1) < 0` has `φ ≤ σ` on `epi f` and `σ ≤ φ` on `B`. -/
theorem ConvexFun.exists_separation_interior_epigraph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hf : ConvexFun f) {x₀ : E} {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) {B : Set (E × ℝ)} (hB : Convex ℝ B)
    (hdisj : Disjoint (interior (epigraph f)) B) {t₀ : ℝ} (ht₀ : (x₀, t₀) ∈ B) :
    ∃ φ : StrongDual ℝ (E × ℝ), ∃ σ : ℝ, φ ((0 : E), (1 : ℝ)) < 0 ∧
      (∀ p ∈ epigraph f, φ p ≤ σ) ∧ ∀ p ∈ B, σ ≤ φ p := by
  have hint := mem_interior_epigraph_of_eventually_le hM (lt_add_one M)
  obtain ⟨φ, σ, h1, h2⟩ := geometric_hahn_banach_open hf.interior isOpen_interior hB hdisj
  have ht₀M : t₀ ≤ M := not_lt.1 fun h ↦
    Set.disjoint_left.1 hdisj (mem_interior_epigraph_of_eventually_le hM h) ht₀
  refine ⟨φ, σ, ?_, fun p hp ↦ ?_, h2⟩
  · have h := (h1 _ hint).trans_le (h2 _ ht₀)
    rw [strongDual_prod_apply φ x₀, strongDual_prod_apply φ x₀] at h
    nlinarith
  · have hcl : p ∈ closure (interior (epigraph f)) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior hf ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (h1 q hq).le) (isClosed_le φ.continuous continuous_const)
      hcl

variable [CompleteSpace H]

/-- The functional `φ` on `H × ℝ` through the Riesz vector of `y ↦ φ (y, 0)`:
`φ (y, s) = ⟪y, v⟫ + s φ (0, 1)`. -/
theorem strongDual_prod_apply_eq_inner (φ : StrongDual ℝ (H × ℝ)) (y : H) (s : ℝ) :
    φ (y, s) = ⟪y, (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))⟫_ℝ
      + s * φ ((0 : H), (1 : ℝ)) := by
  rw [strongDual_prod_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- **Affine minorant from a supporting functional**: if a continuous linear functional `φ` on
`H × ℝ` with `φ (0, 1) < 0` is at most `σ` on the epigraph of `f`, then
`y ↦ ⟪y, v⟫ / (-φ (0, 1)) - σ / (-φ (0, 1))` lies below `f`, where `v` represents `φ (·, 0)`.
No hypothesis on `f` is needed. -/
theorem affine_le_of_forall_mem_epigraph_le (φ : StrongDual ℝ (H × ℝ))
    (hφ0 : φ ((0 : H), (1 : ℝ)) < 0) {σ : ℝ} (hφ : ∀ p ∈ epigraph f, φ p ≤ σ) (y : H) :
    ((⟪y, (-φ ((0 : H), (1 : ℝ)))⁻¹ •
        (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))⟫_ℝ -
        (-φ ((0 : H), (1 : ℝ)))⁻¹ * σ : ℝ) : EReal) ≤ f y := by
  have hpos : 0 < -φ ((0 : H), (1 : ℝ)) := neg_pos.2 hφ0
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h := hφ (y, t) ht1.le
  rw [strongDual_prod_apply_eq_inner φ y t] at h
  rw [EReal.coe_lt_coe_iff, real_inner_smul_right, ← mul_sub, lt_inv_mul_iff₀ hpos] at ht2
  linarith

/-- **Subgradient from a supporting functional**: if a continuous linear functional `φ` on `H × ℝ`
with `φ (0, 1) < 0` attains its maximum over the epigraph of `f` at `(x, f x)`, then the vector
representing `y ↦ φ (y, 0) / (-φ (0, 1))` is a subgradient of `f` at `x`. -/
theorem hasSubgradientAt_of_forall_mem_epigraph_le (φ : StrongDual ℝ (H × ℝ))
    (hφ0 : φ ((0 : H), (1 : ℝ)) < 0) {r : ℝ} (hr : f x = r)
    (hφ : ∀ p ∈ epigraph f, φ p ≤ φ (x, r)) :
    HasSubgradientAt f ((-φ ((0 : H), (1 : ℝ)))⁻¹ •
      (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))) x := by
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  refine le_trans (le_of_eq ?_) (affine_le_of_forall_mem_epigraph_le φ hφ0 hφ y)
  have hne : φ ((0 : H), (1 : ℝ)) ≠ 0 := hφ0.ne
  rw [strongDual_prod_apply_eq_inner φ x r, inner_sub_left, real_inner_smul_right,
    real_inner_smul_right]
  congr 1
  field_simp
  ring

/-- **Max formula**, the hard direction: let `f` be convex, `f x > ⊥`, and bounded above near `x`.
If `f x + t α ≤ f (x + t • d)` for every `t > 0`, then some subgradient `v` of `f` at `x` has
`α ≤ ⟪d, v⟫`. The case `d = 0`, `α = 0` is the existence of subgradients. The proof separates the
interior of the epigraph from the ray `{(x + t • d, f x + t α) | t ≥ 0}`. -/
theorem ConvexFun.exists_mem_subdifferential_le_inner (hf : ConvexFun f) (hbot : ⊥ < f x)
    {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) {d : H} {α : ℝ}
    (hd : ∀ t : ℝ, 0 < t → f x + ((t * α : ℝ) : EReal) ≤ f (x + t • d)) :
    ∃ v ∈ subdifferential f x, α ≤ ⟪d, v⟫_ℝ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal,
    (EReal.coe_toReal (hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)).ne hbot.ne').symm⟩
  -- the ray from `(x, r)` in the direction `(d, α)`
  set B : Set (H × ℝ) := (fun t : ℝ ↦ ((x + t • d, r + t * α) : H × ℝ)) '' Ici 0 with hBdef
  have hB : Convex ℝ B := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ a b ha hb hab
    refine ⟨a * t + b * s, by simp only [mem_Ici] at ht hs ⊢; positivity, Prod.ext ?_ ?_⟩
    · show x + (a * t + b * s) • d = a • (x + t • d) + b • (x + s • d)
      conv_lhs => rw [← one_smul ℝ x, ← hab]
      simp only [add_smul, smul_add, smul_smul]
      abel
    · show r + (a * t + b * s) * α = a * (r + t * α) + b * (r + s * α)
      linear_combination (-r) * hab
  have hdisj : Disjoint (interior (epigraph f)) B := by
    rw [Set.disjoint_left]
    rintro p hp ⟨t, ht, rfl⟩
    have h := lt_of_mem_interior_epigraph hp
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
    · simp [hr] at h
    · have h' := hd t ht
      rw [hr, ← EReal.coe_add] at h'
      exact (not_le.2 h) h'
  have hx0 : ((x, r) : H × ℝ) ∈ B := ⟨0, mem_Ici.2 le_rfl, by simp⟩
  obtain ⟨φ, σ, hφ0, hφσ, hφ2⟩ := hf.exists_separation_interior_epigraph hM hB hdisj hx0
  have hφepi : ∀ p ∈ epigraph f, φ p ≤ φ (x, r) := fun p hp ↦ (hφσ p hp).trans (hφ2 _ hx0)
  refine ⟨_, hasSubgradientAt_of_forall_mem_epigraph_le φ hφ0 hr hφepi, ?_⟩
  -- the point `t = 1` of the ray
  have h1 : φ (x, r) ≤ φ (x + d, r + α) := by
    refine (hφσ _ (by simp [hr])).trans (hφ2 _ ⟨1, mem_Ici.2 zero_le_one, ?_⟩)
    simp
  rw [strongDual_prod_apply φ x, strongDual_prod_apply φ (x + d), map_add] at h1
  rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    le_inv_mul_iff₀ (neg_pos.2 hφ0)]
  nlinarith

/-- **Max formula** [R, Theorem 23.4][R] (there on `ℝⁿ`, at points of `ri (dom f)`),
[BC, Theorem 17.18][BC] (there for proper `f` continuous at `x`): for a convex `f` with `f x > ⊥`
that is bounded above near `x`, the largest value of `⟪d, v⟫`
over `v ∈ ∂f x` (it is attained, `exists_isMaxOn_inner`) is the one-sided directional derivative of
`f` at `x` in the direction `d`. Stated without directional derivatives: some subgradient has
`⟪d, v⟫ ≥ α` iff `f x + t α ≤ f (x + t • d)` for every `t > 0`. By convexity it suffices that this
holds for small `t > 0` (`ConvexFun.forall_le_of_eventually_le`). -/
theorem ConvexFun.exists_mem_subdifferential_le_inner_iff (hf : ConvexFun f) (hbot : ⊥ < f x)
    {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : H) (α : ℝ) :
    (∃ v ∈ subdifferential f x, α ≤ ⟪d, v⟫_ℝ) ↔
      ∀ t : ℝ, 0 < t → f x + ((t * α : ℝ) : EReal) ≤ f (x + t • d) := by
  refine ⟨?_, hf.exists_mem_subdifferential_le_inner hbot hM⟩
  rintro ⟨v, hv, hαv⟩ t ht
  have h := hv.le (x + t • d)
  rw [add_sub_cancel_left, real_inner_smul_left] at h
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hαv ht.le))).trans h

/-- On a subdifferential as in the max formula, `⟪d, ·⟫` attains its maximum. -/
theorem ConvexFun.exists_isMaxOn_inner (hf : ConvexFun f) (hbot : ⊥ < f x) {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : H) :
    ∃ v ∈ subdifferential f x, IsMaxOn (fun w ↦ ⟪d, w⟫_ℝ) (subdifferential f x) v := by
  obtain ⟨v₀, hv₀⟩ : (subdifferential f x).Nonempty := by
    obtain ⟨v, hv, -⟩ := hf.exists_mem_subdifferential_le_inner hbot hM (d := 0) (α := 0)
      fun t _ ↦ by simp
    exact ⟨v, hv⟩
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hv₀
  obtain ⟨C, hC⟩ := (isBounded_subdifferential_of_eventually_le hM).exists_norm_le
  have hbdd : BddAbove ((fun w ↦ ⟪d, w⟫_ℝ) '' subdifferential f x) := by
    refine ⟨‖d‖ * C, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm d w).trans (mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg d))
  set α := sSup ((fun w ↦ ⟪d, w⟫_ℝ) '' subdifferential f x)
  suffices hα : ∀ t : ℝ, 0 < t → f x + ((t * α : ℝ) : EReal) ≤ f (x + t • d) by
    obtain ⟨v, hv, hαv⟩ := hf.exists_mem_subdifferential_le_inner hbot hM hα
    exact ⟨v, hv, fun w hw ↦ (le_csSup hbdd (mem_image_of_mem _ hw)).trans hαv⟩
  intro t ht
  -- `f (x + t • d) ≥ r + t ⟪d, w⟫` for every subgradient `w`, hence `≥ r + t α`
  have hle : ∀ w ∈ subdifferential f x, ((r + t * ⟪d, w⟫_ℝ : ℝ) : EReal) ≤ f (x + t • d) :=
    fun w hw ↦ by
      have := (hasSubgradientAt_iff_of_eq_coe hr).1 hw (x + t • d)
      rwa [add_sub_cancel_left, real_inner_smul_left] at this
  rw [hr, ← EReal.coe_add]
  induction hy : f (x + t • d) with
  | bot => exact absurd (le_bot_iff.1 (hy ▸ hle v₀ hv₀)) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe s =>
    rw [hy] at hle
    refine EReal.coe_le_coe_iff.2 ?_
    have : α ≤ (s - r) / t := csSup_le (Set.Nonempty.image _ ⟨v₀, hv₀⟩) <| by
      rintro _ ⟨w, hw, rfl⟩
      rw [le_div_iff₀ ht]
      have := EReal.coe_le_coe_iff.1 (hle w hw)
      linarith
    rw [le_div_iff₀ ht] at this
    linarith

/-- **Existence of subgradients** [BC, Proposition 16.17][BC] with [BC, Theorem 8.38][BC]: a convex
function `f` with `f x > ⊥` that is bounded above on a neighborhood of `x` has a subgradient at
`x`. -/
theorem ConvexFun.nonempty_subdifferential_of_eventually_le (hf : ConvexFun f) (hbot : ⊥ < f x)
    {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) : (subdifferential f x).Nonempty := by
  obtain ⟨v, hv, -⟩ := hf.exists_mem_subdifferential_le_inner hbot hM (d := 0) (α := 0)
    fun t _ ↦ by simp
  exact ⟨v, hv⟩

/-- A convex function has a subgradient at every point of its domain where it is continuous and
greater than `⊥` [BC, Proposition 16.17][BC]. -/
theorem ConvexFun.nonempty_subdifferential_of_continuousAt (hf : ConvexFun f)
    (hfc : ContinuousAt f x) (hx : x ∈ effectiveDomain f) (hbot : ⊥ < f x) :
    (subdifferential f x).Nonempty := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx
  exact hf.nonempty_subdifferential_of_eventually_le hbot hM

/-- A continuous convex function `f : H → ℝ` has a subgradient at every point
[BC, Proposition 16.17][BC]. -/
theorem nonempty_subdifferential_of_continuous {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hfc : Continuous f) (x : H) : (subdifferential (fun y ↦ (f y : EReal)) x).Nonempty :=
  (convexFun_coe_iff.2 hf).nonempty_subdifferential_of_continuousAt
    (continuous_coe_real_ereal.comp hfc).continuousAt (by simp) (by simp)

/-- In finite dimension, a convex function has a subgradient at every interior point of its
domain where it is greater than `⊥`; this is the interior case of [R, Theorem 23.4][R], which
treats the relative interior. -/
theorem ConvexFun.nonempty_subdifferential_of_mem_interior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hx : x ∈ interior (effectiveDomain f)) (hbot : ⊥ < f x) :
    (subdifferential f x).Nonempty := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hx
  exact hf.nonempty_subdifferential_of_eventually_le hbot hM

end Existence

end ConvexAnalysis
