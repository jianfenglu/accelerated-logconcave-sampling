/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Subgradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Fenchel conjugate

The Fenchel conjugate `f* u = ⨆ x, ⟪x, u⟫ - f x` of an extended valued function `f : H → EReal` on a
real inner product space, with the Fenchel–Young inequality, subgradients as the case of equality,
weak Fenchel–Rockafellar duality, a calculus of conjugates, and support functions.

## Main definitions

* `ConvexAnalysis.fenchelConjugate f`: the Fenchel conjugate `f* u = ⨆ x, ⟪x, u⟫ - f x` of
  `f : H → EReal`, also called the Legendre–Fenchel transform.
* `ConvexAnalysis.supportFunction C`: the support function `σ_C u = ⨆ x ∈ C, ⟪x, u⟫`.

## Main statements

* `ConvexAnalysis.inner_sub_le_fenchelConjugate`: the **Fenchel–Young inequality**
  `⟪x, u⟫ - f x ≤ f* u`, for every `f`.
* `ConvexAnalysis.convexFun_fenchelConjugate` and
  `ConvexAnalysis.lowerSemicontinuous_fenchelConjugate`: `f*` is convex and lower semicontinuous,
  for every `f`.
* `ConvexAnalysis.fenchelConjugate_fenchelConjugate_le`: `f** ≤ f`.
* `ConvexAnalysis.hasSubgradientAt_iff_fenchelConjugate_eq`: `u ∈ ∂f x` iff equality holds in
  Fenchel–Young, and then `x ∈ ∂f* u`
  (`ConvexAnalysis.HasSubgradientAt.hasSubgradientAt_fenchelConjugate`); the additive forms
  `inner_le_add_fenchelConjugate` and `IsProper.hasSubgradientAt_iff_add_fenchelConjugate_eq`.
* `ConvexAnalysis.isProper_fenchelConjugate_iff`: `f*` is proper iff `dom f ≠ ∅` and `f` has an
  affine minorant; in particular if `f` has a subgradient somewhere.
* `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_le_iInf_add_comp`: **weak Fenchel–Rockafellar
  duality**, `sup_w -f* (A† w) - g* (-w) ≤ inf_x f x + g (A x)`, for every `f`, `g` and `A`.
* Calculus: `fenchelConjugate_add_const`, `fenchelConjugate_add_inner`,
  `fenchelConjugate_comp_add_right`, `fenchelConjugate_const_mul`, `fenchelConjugate_iInf`,
  composition with isometries and invertible linear maps; `f*** = f*`, `f* 0 = -inf f`.
* Examples: `ι_C* = σ_C` (`fenchelConjugate_convexIndicator`), `0* = ι_{0}`, `⟪a, ·⟫* = ι_{a}`,
  `(½‖·‖²)* = ½‖·‖²` (`fenchelConjugate_half_norm_sq`), `‖·‖* = ι_B` for the closed unit ball
  (`fenchelConjugate_norm`).

## Implementation notes

The difference `⟪x, u⟫ - f x` is taken in `EReal`, so a point with `f x = ⊤` contributes `⊥` and a
point with `f x = ⊥` makes `f* ≡ ⊤`. Fenchel–Young is stated with the difference, which holds for
every `f`; the form `⟪x, u⟫ ≤ f x + f* u` fails exactly when `f x = ⊥` or `f ≡ ⊤`, because
`⊥ + ⊤ = ⊥` (`DESIGN.md`, section 3). The biconjugate is `fenchelConjugate (fenchelConjugate f)`;
the pairing is symmetric, so no separate definition is needed. There is no notation: `f*` would
clash with multiplication and `f⋆` with `star`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 13, 15 and 16.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 12 and 13,
  Theorem 23.5, Corollary 30.2.2 and Theorem 31.1.

## Tags

Fenchel conjugate, Legendre–Fenchel transform, Fenchel–Young inequality, support function,
biconjugate, weak duality
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

section EReal

/-! Helper lemmas on `EReal` subtraction. Mathlib's `sub_le_comm` and `sub_add_eq_add_sub` need
an ordered group or a `SubtractionCommMonoid`, which `EReal` is not. -/

/-- `a - b ≤ c ↔ a - c ≤ b` in `EReal`. -/
theorem ereal_sub_le_comm {a b c : EReal} : a - b ≤ c ↔ a - c ≤ b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> induction c using EReal.rec <;>
    simp [EReal.sub_top, ← EReal.coe_sub]
  constructor <;> intro h <;> linarith

/-- `a - b + c = a + c - b` in `EReal`. -/
theorem ereal_sub_add_eq_add_sub (a b c : EReal) : a - b + c = a + c - b := by
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]

/-- `a - (b + c) = a - c - b` in `EReal`, for real `c`. -/
theorem ereal_sub_add_coe (a b : EReal) (c : ℝ) : a - (b + c) = a - c - b := by
  rw [sub_eq_add_neg, EReal.neg_add (by simp) (by simp), sub_eq_add_neg, sub_eq_add_neg,
    sub_eq_add_neg, add_comm (-b), add_assoc]

end EReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}
  {u x : H}

/-- The **Fenchel conjugate** `f* u = ⨆ x, ⟪x, u⟫ - f x` [BC, Definition 13.1][BC],
[R, Section 12][R]. -/
noncomputable def fenchelConjugate (f : H → EReal) (u : H) : EReal :=
  ⨆ x, ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x

/-- The **Fenchel–Young inequality** `⟪x, u⟫ - f x ≤ f* u`, for every `f`. -/
theorem inner_sub_le_fenchelConjugate (f : H → EReal) (x u : H) :
    ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x ≤ fenchelConjugate f u :=
  le_iSup (fun x ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x) x

/-- `f* u ≤ c` iff `⟪x, u⟫ - f x ≤ c` for every `x`. -/
theorem fenchelConjugate_le_iff {c : EReal} :
    fenchelConjugate f u ≤ c ↔ ∀ x, ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x ≤ c :=
  iSup_le_iff

/-- The linear function `⟪x, ·⟫` minus an `EReal` constant is convex; for `c = ⊥` it is `⊤`, for
`c = ⊤` it is `⊥`. -/
theorem convexFun_inner_sub (x : H) (c : EReal) :
    ConvexFun (fun u ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - c) := by
  induction c using EReal.rec with
  | bot => simpa [EReal.coe_sub_bot] using (convexFun_top : ConvexFun fun _ : H ↦ (⊤ : EReal))
  | top => simpa [EReal.sub_top] using (convexFun_bot : ConvexFun fun _ : H ↦ (⊥ : EReal))
  | coe r =>
    have h : ConvexOn ℝ univ (fun u ↦ ⟪x, u⟫_ℝ - r) := by
      refine ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
      linear_combination r * hab
    simpa [← EReal.coe_sub] using convexFun_coe_iff.2 h

/-- The linear function `⟪x, ·⟫` minus an `EReal` constant is continuous. -/
theorem continuous_inner_sub (x : H) (c : EReal) :
    Continuous (fun u ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - c) := by
  induction c using EReal.rec with
  | bot => simpa [EReal.coe_sub_bot] using continuous_const
  | top => simpa [EReal.sub_top] using continuous_const
  | coe r =>
    have h : Continuous fun u ↦ ((⟪x, u⟫_ℝ - r : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (f := fun u ↦ ⟪x, u⟫_ℝ - r) (by fun_prop)
    simpa [← EReal.coe_sub] using h

/-- The conjugate of any function is convex [BC, Proposition 13.13][BC]. -/
theorem convexFun_fenchelConjugate (f : H → EReal) : ConvexFun (fenchelConjugate f) :=
  ConvexFun.iSup fun x ↦ convexFun_inner_sub x (f x)

/-- The conjugate of any function is lower semicontinuous [BC, Proposition 13.13][BC]. -/
theorem lowerSemicontinuous_fenchelConjugate (f : H → EReal) :
    LowerSemicontinuous (fenchelConjugate f) :=
  lowerSemicontinuous_iSup fun x ↦ (continuous_inner_sub x (f x)).lowerSemicontinuous

/-- The biconjugate lies below the function: `f** ≤ f`. -/
theorem fenchelConjugate_fenchelConjugate_le (f : H → EReal) (x : H) :
    fenchelConjugate (fenchelConjugate f) x ≤ f x := by
  refine iSup_le fun u ↦ ?_
  rw [ereal_sub_le_comm, real_inner_comm]
  exact inner_sub_le_fenchelConjugate f x u

/-- Conjugation reverses the order. -/
theorem fenchelConjugate_anti (h : ∀ x, f x ≤ g x) (u : H) :
    fenchelConjugate g u ≤ fenchelConjugate f u :=
  iSup_mono fun x ↦ EReal.sub_le_sub le_rfl (h x)

/-- If `f` takes the value `⊥` somewhere, then `f* ≡ ⊤`. -/
theorem fenchelConjugate_eq_top_of_eq_bot (hx : f x = ⊥) (u : H) : fenchelConjugate f u = ⊤ :=
  top_le_iff.1 <| by
    simpa [hx, EReal.coe_sub_bot] using inner_sub_le_fenchelConjugate f x u

/-- The conjugate of the constant function `⊤` is the constant `⊥`. -/
@[simp]
theorem fenchelConjugate_top : fenchelConjugate (⊤ : H → EReal) = ⊥ := by
  ext u
  simp [fenchelConjugate, EReal.sub_top]

/-- The conjugate of the constant function `⊥` is the constant `⊤`. -/
@[simp]
theorem fenchelConjugate_bot : fenchelConjugate (⊥ : H → EReal) = ⊤ := by
  ext u
  exact fenchelConjugate_eq_top_of_eq_bot (x := 0) rfl u

/-- If the domain of `f` is nonempty, then `f* > ⊥` everywhere. -/
theorem bot_lt_fenchelConjugate (hx : x ∈ effectiveDomain f) (u : H) :
    ⊥ < fenchelConjugate f u := by
  obtain ⟨t, ht⟩ := mem_effectiveDomain_iff_exists_le.1 hx
  refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate f x u)
  calc (⊥ : EReal) < ((⟪x, u⟫_ℝ - t : ℝ) : EReal) := EReal.bot_lt_coe _
    _ ≤ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x := by
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub le_rfl ht

/-- Subgradients through the conjugate: if `f x = r`, then `u ∈ ∂f x` iff `f* u ≤ ⟪x, u⟫ - r`. -/
theorem hasSubgradientAt_iff_fenchelConjugate_le {r : ℝ} (hr : f x = r) :
    HasSubgradientAt f u x ↔ fenchelConjugate f u ≤ ((⟪x, u⟫_ℝ - r : ℝ) : EReal) := by
  rw [hasSubgradientAt_iff_of_eq_coe hr, fenchelConjugate_le_iff]
  refine forall_congr' fun y ↦ ?_
  rw [ereal_sub_le_comm, ← EReal.coe_sub]
  have e : r + ⟪y - x, u⟫_ℝ = ⟪y, u⟫_ℝ - (⟪x, u⟫_ℝ - r) := by
    rw [inner_sub_left]
    ring
  rw [e]

/-- **Equality in Fenchel–Young** [BC, Proposition 16.10][BC] (there for proper `f`): if `f x = r`,
then `u ∈ ∂f x` iff `f* u = ⟪x, u⟫ - r`. -/
theorem hasSubgradientAt_iff_fenchelConjugate_eq {r : ℝ} (hr : f x = r) :
    HasSubgradientAt f u x ↔ fenchelConjugate f u = ((⟪x, u⟫_ℝ - r : ℝ) : EReal) := by
  refine ⟨fun h ↦ le_antisymm ((hasSubgradientAt_iff_fenchelConjugate_le hr).1 h) ?_,
    fun h ↦ (hasSubgradientAt_iff_fenchelConjugate_le hr).2 h.le⟩
  have h := inner_sub_le_fenchelConjugate f x u
  rwa [hr, ← EReal.coe_sub] at h

/-- At a subgradient, `f* u = ⟪x, u⟫ - f x`. -/
theorem HasSubgradientAt.fenchelConjugate_eq (h : HasSubgradientAt f u x) :
    fenchelConjugate f u = ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x := by
  obtain ⟨r, hr⟩ := h.exists_coe
  rw [(hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h, hr, EReal.coe_sub]

/-- If `u ∈ ∂f x`, then `x ∈ ∂f* u`, for every `f`. The converse holds wherever `f** x = f x`
(`HasSubgradientAt.of_hasSubgradientAt_fenchelConjugate`). -/
theorem HasSubgradientAt.hasSubgradientAt_fenchelConjugate (h : HasSubgradientAt f u x) :
    HasSubgradientAt (fenchelConjugate f) x u := by
  obtain ⟨r, hr⟩ := h.exists_coe
  have hu := (hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h
  rw [hasSubgradientAt_iff_of_eq_coe hu]
  intro v
  have hv := inner_sub_le_fenchelConjugate f x v
  rw [hr, ← EReal.coe_sub] at hv
  refine le_trans (le_of_eq ?_) hv
  congr 1
  rw [inner_sub_left, real_inner_comm x v, real_inner_comm x u]
  ring

/-- If `f` has a subgradient somewhere, then `f*` is proper. -/
theorem HasSubgradientAt.isProper_fenchelConjugate (h : HasSubgradientAt f u x) :
    IsProper (ConvexAnalysis.fenchelConjugate f) :=
  h.hasSubgradientAt_fenchelConjugate.isProper

/-- The converse of `HasSubgradientAt.hasSubgradientAt_fenchelConjugate` at points where
`f** x = f x`: then `x ∈ ∂f* u` implies `u ∈ ∂f x`. -/
theorem HasSubgradientAt.of_hasSubgradientAt_fenchelConjugate
    (h : HasSubgradientAt (ConvexAnalysis.fenchelConjugate f) x u)
    (hx : ConvexAnalysis.fenchelConjugate (ConvexAnalysis.fenchelConjugate f) x = f x) :
    HasSubgradientAt f u x := by
  have h2 := h.hasSubgradientAt_fenchelConjugate
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · rw [ConvexAnalysis.mem_effectiveDomain, ← hx]
    exact h2.mem_effectiveDomain
  · rw [← hx]
    exact h2.bot_lt
  · rw [← hx]
    exact (h2.le y).trans (fenchelConjugate_fenchelConjugate_le f y)

/-- At a point with a subgradient, `f** x = f x`; no convexity, lower semicontinuity or
completeness is needed. -/
theorem HasSubgradientAt.fenchelConjugate_fenchelConjugate_apply (h : HasSubgradientAt f u x) :
    ConvexAnalysis.fenchelConjugate (ConvexAnalysis.fenchelConjugate f) x = f x := by
  refine le_antisymm (fenchelConjugate_fenchelConjugate_le f x) ?_
  obtain ⟨r, hr⟩ := h.exists_coe
  have hu := (hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h
  refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ u x)
  rw [hu, hr, ← EReal.coe_sub, real_inner_comm]
  congr 1
  ring

/-- `f* u ≤ c` iff `⟪·, u⟫ - c` is an affine minorant of `f`, for every `c : EReal`. -/
theorem fenchelConjugate_le_iff' {c : EReal} :
    fenchelConjugate f u ≤ c ↔ ∀ x, ((⟪x, u⟫_ℝ : ℝ) : EReal) - c ≤ f x :=
  fenchelConjugate_le_iff.trans (forall_congr' fun _ ↦ ereal_sub_le_comm)

/-- `f*` is proper iff the domain of `f` is nonempty and `f` has an affine minorant. -/
theorem isProper_fenchelConjugate_iff :
    IsProper (fenchelConjugate f) ↔
      (effectiveDomain f).Nonempty ∧ ∃ u : H, ∃ c : ℝ, ∀ x, ((⟪x, u⟫_ℝ - c : ℝ) : EReal) ≤ f x := by
  constructor
  · rintro ⟨hbot, u, hu⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
      have : fenchelConjugate f 0 = ⊥ := by
        refine le_bot_iff.1 (iSup_le fun x ↦ ?_)
        have hx : f x = ⊤ := by simpa using h x
        simp [hx]
      exact (hbot 0).ne' this
    · obtain ⟨c, hc, -⟩ := EReal.lt_iff_exists_real_btwn.1 (mem_effectiveDomain.1 hu)
      refine ⟨u, c, fun x ↦ ?_⟩
      have h := (inner_sub_le_fenchelConjugate f x u).trans hc.le
      rw [ereal_sub_le_comm] at h
      rwa [EReal.coe_sub]
  · rintro ⟨⟨y, hy⟩, u, c, hc⟩
    refine ⟨bot_lt_fenchelConjugate hy, u, ?_⟩
    refine lt_of_le_of_lt (fenchelConjugate_le_iff.2 fun x ↦ ?_) (EReal.coe_lt_top c)
    rw [ereal_sub_le_comm, ← EReal.coe_sub]
    exact hc x

/-- If `f*` is proper, so is `f`. -/
theorem IsProper.of_fenchelConjugate (h : IsProper (fenchelConjugate f)) : IsProper f := by
  obtain ⟨hd, u, c, hc⟩ := isProper_fenchelConjugate_iff.1 h
  exact ⟨fun x ↦ (EReal.bot_lt_coe _).trans_le (hc x), hd⟩

/-- `f* u = ⊥` iff `f ≡ ⊤`. -/
theorem fenchelConjugate_eq_bot_iff : fenchelConjugate f u = ⊥ ↔ ∀ x, f x = ⊤ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    exact (bot_lt_fenchelConjugate (x := x) (lt_top_iff_ne_top.2 hx) u).ne' h
  · have : f = ⊤ := funext h
    subst this
    simp

/-- **Fenchel–Young inequality**, additive form `⟪x, u⟫ ≤ f x + f* u`, if `f x > ⊥` and the domain
of `f` is nonempty; this is *Fenchel's inequality* of [R, Section 12][R]. Without these hypotheses
it fails, since `⊥ + ⊤ = ⊥`. -/
theorem inner_le_add_fenchelConjugate (hx : ⊥ < f x) (hf : (effectiveDomain f).Nonempty)
    (u : H) : ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ f x + fenchelConjugate f u := by
  obtain ⟨y, hy⟩ := hf
  have hb := bot_lt_fenchelConjugate hy u
  have h := inner_sub_le_fenchelConjugate f x u
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl hx.ne') (.inr hb.ne')).1 h

/-- **Equality in Fenchel–Young** for proper `f` [BC, Proposition 16.10][BC],
[R, Theorem 23.5][R] ((a) ⇔ (d), there for convex `f`): `u ∈ ∂f x` iff `f x + f* u = ⟪x, u⟫`. -/
theorem IsProper.hasSubgradientAt_iff_add_fenchelConjugate_eq (hf : IsProper f) :
    HasSubgradientAt f u x ↔ f x + fenchelConjugate f u = ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h.exists_coe
    rw [(hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h, hr, ← EReal.coe_add]
    congr 1
    ring
  · intro h
    obtain ⟨y, hy⟩ := hf.nonempty_effectiveDomain
    have hb := (bot_lt_fenchelConjugate hy u).ne'
    obtain ⟨hxt, hut⟩ :=
      (EReal.add_ne_top_iff_ne_top₂ (hf.ne_bot x) hb).1 (h ▸ EReal.coe_ne_top _)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨_, (EReal.coe_toReal hxt (hf.ne_bot x)).symm⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, fenchelConjugate f u = s := ⟨_, (EReal.coe_toReal hut hb).symm⟩
    rw [hr, hs, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    rw [hasSubgradientAt_iff_fenchelConjugate_eq hr, hs, EReal.coe_eq_coe_iff]
    linarith

/-- `f*** = f*`. -/
theorem fenchelConjugate_fenchelConjugate_fenchelConjugate (f : H → EReal) :
    fenchelConjugate (fenchelConjugate (fenchelConjugate f)) = fenchelConjugate f := by
  ext u
  exact le_antisymm (fenchelConjugate_fenchelConjugate_le _ u)
    (fenchelConjugate_anti (fenchelConjugate_fenchelConjugate_le f) u)

/-- `f* 0 = -inf f`. -/
theorem fenchelConjugate_apply_zero (f : H → EReal) : fenchelConjugate f 0 = -⨅ x, f x := by
  simp only [fenchelConjugate, inner_zero_right, EReal.coe_zero, zero_sub]
  exact (EReal.negOrderIso.map_iInf f).symm

/-- The conjugate of a pointwise infimum is the supremum of the conjugates, for every family. -/
theorem fenchelConjugate_iInf {ι : Sort*} (f : ι → H → EReal) (u : H) :
    fenchelConjugate (fun x ↦ ⨅ i, f i x) u = ⨆ i, fenchelConjugate (f i) u := by
  simp only [fenchelConjugate]
  rw [iSup_comm]
  refine iSup_congr fun x ↦ ?_
  rw [sub_eq_add_neg, add_comm, show -(⨅ i, f i x) = ⨆ i, -f i x from
    EReal.negOrderIso.map_iInf (f · x), ereal_iSup_add_coe]
  simp [sub_eq_add_neg, add_comm]

/-- Conjugate of `f + c`: `(f + c)* = f* - c`. -/
theorem fenchelConjugate_add_const (f : H → EReal) (c : ℝ) (u : H) :
    fenchelConjugate (fun y ↦ f y + c) u = fenchelConjugate f u - c := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, fenchelConjugate, fenchelConjugate, ereal_iSup_add_coe]
  refine iSup_congr fun x ↦ ?_
  rw [ereal_sub_add_coe, ereal_sub_add_eq_add_sub, EReal.coe_neg, ← sub_eq_add_neg]

/-- Conjugate of `f + ⟪a, ·⟫`: `(f + ⟪a, ·⟫)* u = f* (u - a)`. -/
theorem fenchelConjugate_add_inner (f : H → EReal) (a u : H) :
    fenchelConjugate (fun y ↦ f y + ⟪a, y⟫_ℝ) u = fenchelConjugate f (u - a) := by
  refine iSup_congr fun x ↦ ?_
  rw [ereal_sub_add_coe, ← EReal.coe_sub, inner_sub_right, real_inner_comm a x]

/-- Conjugate of a translate: `(f (· + a))* u = f* u - ⟪a, u⟫`. -/
theorem fenchelConjugate_comp_add_right (f : H → EReal) (a u : H) :
    fenchelConjugate (fun y ↦ f (y + a)) u = fenchelConjugate f u - ⟪a, u⟫_ℝ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, fenchelConjugate, fenchelConjugate, ereal_iSup_add_coe,
    ← (Equiv.addRight a).iSup_comp (g := fun y ↦ ((⟪y, u⟫_ℝ : ℝ) : EReal) - f y + ↑(-⟪a, u⟫_ℝ))]
  refine iSup_congr fun x ↦ ?_
  rw [Equiv.coe_addRight, ereal_sub_add_eq_add_sub, ← EReal.coe_add, inner_add_left]
  congr 2
  ring

/-- Conjugate of a positive multiple: `(c f)* u = c f* (u / c)` for `c > 0`. -/
theorem fenchelConjugate_const_mul {c : ℝ} (hc : 0 < c) (f : H → EReal) (u : H) :
    fenchelConjugate (fun y ↦ (c : EReal) * f y) u = c * fenchelConjugate f (c⁻¹ • u) := by
  rw [← mulOrderIso_apply hc, fenchelConjugate, fenchelConjugate, (mulOrderIso hc).map_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [mulOrderIso_apply, EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le)
    (EReal.coe_ne_top c), ← EReal.coe_mul, real_inner_smul_right, mul_inv_cancel_left₀ hc.ne']

/-- Composition with a linear isometry equivalence: `(f ∘ U)* = f* ∘ U`. -/
theorem fenchelConjugate_comp_linearIsometryEquiv (U : H ≃ₗᵢ[ℝ] H) (f : H → EReal) :
    fenchelConjugate (f ∘ U) = fenchelConjugate f ∘ U := by
  ext u
  simp only [fenchelConjugate, Function.comp_apply]
  rw [← U.toEquiv.iSup_comp (g := fun y ↦ ((⟪y, U u⟫_ℝ : ℝ) : EReal) - f y)]
  refine iSup_congr fun x ↦ ?_
  simp [LinearIsometryEquiv.inner_map_map]

/-- `-f* u ≤ f x - ⟪x, u⟫`, for every `f`: Fenchel–Young in the form used for weak duality. -/
theorem neg_fenchelConjugate_le (f : H → EReal) (x u : H) :
    -fenchelConjugate f u ≤ f x - ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  have h := EReal.neg_le_neg_iff.2 (inner_sub_le_fenchelConjugate f x u)
  rwa [EReal.neg_sub (by simp) (by simp), add_comm, ← sub_eq_add_neg] at h

section LinearMap

variable [CompleteSpace H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K]

open scoped InnerProduct

/-- `(g ∘ A)* (A† w) ≤ g* w`, for every `g` and every bounded linear map `A`. -/
theorem fenchelConjugate_comp_adjoint_le (g : K → EReal) (A : H →L[ℝ] K) (w : K) :
    fenchelConjugate (g ∘ A) ((A†) w) ≤ fenchelConjugate g w := by
  refine iSup_le fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_sub_le_fenchelConjugate g (A x) w

/-- Composition with an invertible bounded linear map: `(f ∘ A)* = f* ∘ (A⁻¹)†`. -/
theorem fenchelConjugate_comp_continuousLinearEquiv (A : H ≃L[ℝ] K) (f : K → EReal) :
    fenchelConjugate (f ∘ A) = fenchelConjugate f ∘ ((A.symm : K →L[ℝ] H)†) := by
  ext u
  simp only [fenchelConjugate, Function.comp_apply]
  rw [← A.toEquiv.iSup_comp
    (g := fun y ↦ ((⟪y, ((A.symm : K →L[ℝ] H)†) u⟫_ℝ : ℝ) : EReal) - f y)]
  refine iSup_congr fun x ↦ ?_
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- **Weak Fenchel–Rockafellar duality** [BC, Propositions 15.18 and 15.21][BC] (there for proper
`f` and `g`; compare [R, Corollary 30.2.2][R] and the proof of [R, Theorem 31.1][R]), for every
`f`, `g` and `A`: `-f* (A† w) - g* (-w) ≤ f x + g (A x)`. -/
theorem neg_fenchelConjugate_sub_le_add_comp (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K)
    (x : H) (w : K) :
    -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) ≤ f x + g (A x) := by
  have h1 := EReal.neg_le_neg_iff.2 (inner_sub_le_fenchelConjugate f x ((A†) w))
  have h2 := EReal.neg_le_neg_iff.2 (inner_sub_le_fenchelConjugate g (A x) (-w))
  rw [EReal.neg_sub (by simp) (by simp)] at h1 h2
  rw [ContinuousLinearMap.adjoint_inner_right] at h1
  rw [inner_neg_right, EReal.coe_neg, neg_neg] at h2
  calc -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)
      = -fenchelConjugate f ((A†) w) + -fenchelConjugate g (-w) := sub_eq_add_neg _ _
    _ ≤ (-((⟪A x, w⟫_ℝ : ℝ) : EReal) + f x) + (((⟪A x, w⟫_ℝ : ℝ) : EReal) + g (A x)) :=
        add_le_add h1 h2
    _ = f x + g (A x) := by
        rw [add_comm (-_ : EReal), add_assoc, ← add_assoc (-_ : EReal), ← EReal.coe_neg,
          ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]

/-- Weak Fenchel–Rockafellar duality as `sup ≤ inf`. -/
theorem iSup_neg_fenchelConjugate_sub_le_iInf_add_comp (f : H → EReal) (g : K → EReal)
    (A : H →L[ℝ] K) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) ≤ ⨅ x, f x + g (A x) :=
  iSup_le fun w ↦ le_iInf fun x ↦ neg_fenchelConjugate_sub_le_add_comp f g A x w

end LinearMap

section SupportFunction

/-- The **support function** `σ_C u = ⨆ x ∈ C, ⟪x, u⟫` of a set `C` [R, Section 13][R];
`σ_∅ = ⊥`. -/
noncomputable def supportFunction (C : Set H) (u : H) : EReal :=
  ⨆ x ∈ C, ((⟪x, u⟫_ℝ : ℝ) : EReal)

variable {C D : Set H}

/-- `⟪x, u⟫ ≤ σ_C u` for every `x ∈ C`. -/
theorem inner_le_supportFunction (hx : x ∈ C) (u : H) :
    ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ supportFunction C u :=
  le_iSup₂ (f := fun x (_ : x ∈ C) ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal)) x hx

/-- The support function of the empty set is the constant `⊥`. -/
@[simp]
theorem supportFunction_empty : supportFunction (∅ : Set H) = ⊥ := by
  ext u
  simp [supportFunction]

/-- The support function of a nonempty set vanishes at `0`. -/
theorem supportFunction_zero (hC : C.Nonempty) : supportFunction C 0 = 0 := by
  obtain ⟨x, hx⟩ := hC
  refine le_antisymm (iSup₂_le fun y _ ↦ by simp) ?_
  simpa using inner_le_supportFunction hx 0

/-- The support function is monotone in the set. -/
theorem supportFunction_mono (h : C ⊆ D) : supportFunction C ≤ supportFunction D :=
  fun _ ↦ biSup_mono h

/-- The support function is positively homogeneous. -/
theorem supportFunction_smul {c : ℝ} (hc : 0 < c) (u : H) :
    supportFunction C (c • u) = c * supportFunction C u := by
  rw [← mulOrderIso_apply hc, supportFunction, supportFunction, (mulOrderIso hc).map_iSup₂]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
  rw [mulOrderIso_apply, real_inner_smul_right, EReal.coe_mul]

/-- The support function does not distinguish a set from its closed convex hull. -/
theorem supportFunction_closedConvexHull (C : Set H) :
    supportFunction (closedConvexHull ℝ C) = supportFunction C := by
  ext u
  refine le_antisymm ?_ (supportFunction_mono subset_closedConvexHull u)
  -- `{x | ⟪x, u⟫ ≤ σ_C u}` is closed and convex and contains `C`
  have hsub : closedConvexHull ℝ C ⊆ {x | ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ supportFunction C u} := by
    refine closedConvexHull_min (fun x hx ↦ inner_le_supportFunction hx u) ?_ ?_
    · intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq] at ha hb ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      generalize supportFunction C u = σ at ha hb ⊢
      induction σ with
      | bot => exact absurd ha (by simp)
      | top => exact le_top
      | coe σ =>
        rw [EReal.coe_le_coe_iff] at ha hb ⊢
        have e : s * σ + t * σ = σ := by rw [← add_mul, hst, one_mul]
        linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
    · exact isClosed_le (continuous_coe_real_ereal.comp (by fun_prop)) continuous_const
  exact iSup₂_le fun x hx ↦ hsub hx

/-- The conjugate of the indicator of `C` is the support function of `C` [BC, Example 13.3][BC]. -/
theorem fenchelConjugate_convexIndicator (C : Set H) :
    fenchelConjugate (convexIndicator C) = supportFunction C := by
  ext u
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · by_cases hx : x ∈ C
    · rw [convexIndicator_of_mem hx, sub_zero]
      exact inner_le_supportFunction hx u
    · rw [convexIndicator_of_notMem hx, EReal.sub_top]
      exact bot_le
  · refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ x u)
    rw [convexIndicator_of_mem hx, sub_zero]

/-- Support functions are convex. -/
theorem convexFun_supportFunction (C : Set H) : ConvexFun (supportFunction C) :=
  fenchelConjugate_convexIndicator C ▸ convexFun_fenchelConjugate _

/-- Support functions are lower semicontinuous. -/
theorem lowerSemicontinuous_supportFunction (C : Set H) :
    LowerSemicontinuous (supportFunction C) :=
  fenchelConjugate_convexIndicator C ▸ lowerSemicontinuous_fenchelConjugate _

/-- The normal cone through the support function: for `x ∈ C`, `u ∈ N_C x` iff
`σ_C u = ⟪x, u⟫`. -/
theorem mem_normalCone_iff_supportFunction_eq (hx : x ∈ C) :
    u ∈ normalCone C x ↔ supportFunction C u = ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  rw [← subdifferential_convexIndicator, mem_subdifferential,
    hasSubgradientAt_iff_fenchelConjugate_eq (r := 0) (by simp [hx]),
    fenchelConjugate_convexIndicator, sub_zero]

end SupportFunction

section Examples

/-- The conjugate of the zero function is the indicator of `{0}`. -/
@[simp]
theorem fenchelConjugate_zero : fenchelConjugate (0 : H → EReal) = convexIndicator {0} := by
  ext u
  by_cases hu : u = 0
  · subst hu
    simp [fenchelConjugate]
  · rw [convexIndicator_of_notMem (by simpa using hu), EReal.eq_top_iff_forall_lt]
    intro M
    refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ (((|M| + 1) / ‖u‖ ^ 2) • u) u)
    have hu2 : 0 < ‖u‖ ^ 2 := by positivity
    simp only [Pi.zero_apply, sub_zero, EReal.coe_lt_coe_iff, real_inner_smul_left,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2.ne']
    linarith [le_abs_self M]

/-- The conjugate of the linear function `⟪a, ·⟫` is the indicator of `{a}`. -/
theorem fenchelConjugate_inner (a : H) :
    fenchelConjugate (fun y ↦ ((⟪a, y⟫_ℝ : ℝ) : EReal)) = convexIndicator {a} := by
  ext u
  have h := fenchelConjugate_add_inner 0 a u
  simp only [Pi.zero_apply, zero_add, fenchelConjugate_zero] at h
  rw [h]
  by_cases hu : u = a
  · rw [convexIndicator_of_mem (by simp [hu]), convexIndicator_of_mem (by simp [hu])]
  · rw [convexIndicator_of_notMem (by simpa [sub_eq_zero] using hu),
      convexIndicator_of_notMem (by simpa using hu)]

/-- `½‖·‖²` is its own conjugate [BC, Example 13.6][BC]. -/
theorem fenchelConjugate_half_norm_sq :
    fenchelConjugate (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) =
      fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
  ext u
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [norm_sub_sq_real x u, sq_nonneg ‖x - u‖]
  · refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ u u)
    rw [← EReal.coe_sub, real_inner_self_eq_norm_sq]
    congr 1
    ring

/-- The conjugate of the norm is the indicator of the closed unit ball [BC, Example 13.3][BC]. -/
theorem fenchelConjugate_norm :
    fenchelConjugate (fun x : H ↦ (‖x‖ : EReal)) = convexIndicator (Metric.closedBall 0 1) := by
  ext u
  by_cases hu : ‖u‖ ≤ 1
  · rw [convexIndicator_of_mem (by simpa using hu)]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [← EReal.coe_sub, EReal.coe_nonpos]
      nlinarith [real_inner_le_norm x u, norm_nonneg x]
    · refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ 0 u)
      simp
  · rw [convexIndicator_of_notMem (by simpa using hu)]
    rw [not_le] at hu
    have hu0 : 0 < ‖u‖ := one_pos.trans hu
    rw [EReal.eq_top_iff_forall_lt]
    intro M
    -- along `t • u`, the value `t ‖u‖ (‖u‖ - 1)` is unbounded
    set t := (|M| + 1) / (‖u‖ * (‖u‖ - 1))
    have hpos : 0 < ‖u‖ * (‖u‖ - 1) := mul_pos hu0 (by linarith)
    have ht : 0 < t := div_pos (by positivity) hpos
    refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ (t • u) u)
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg ht.le]
    have e : t * ‖u‖ ^ 2 - t * ‖u‖ = |M| + 1 := by
      rw [show t * ‖u‖ ^ 2 - t * ‖u‖ = t * (‖u‖ * (‖u‖ - 1)) by ring, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    linarith [le_abs_self M]

end Examples

end ConvexAnalysis
