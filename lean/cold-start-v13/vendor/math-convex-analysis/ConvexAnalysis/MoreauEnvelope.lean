/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Prox
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The Moreau envelope

The Moreau envelope `e_γ f x = ⨅ y, f y + ‖y - x‖² / (2γ)` of `f : H → EReal`. For a proper lower
semicontinuous convex `f` on a real Hilbert space it is a real valued convex `C¹` function with a
`γ⁻¹`-Lipschitz gradient `(x - prox_{γf} x) / γ`, and it has the same minimizers as `f`.

## Main definitions

* `ConvexAnalysis.moreauEnvelope γ f x = ⨅ y, f y + ‖y - x‖² / (2γ)`, the Moreau envelope (Moreau–
  Yosida regularization) of `f : H → EReal` with parameter `γ`.

## Main statements

For every `f` and `γ > 0`:

* `ConvexAnalysis.moreauEnvelope_le`, `ConvexAnalysis.iInf_moreauEnvelope`: `e_γ f ≤ f`, with the
  same infimum; `moreauEnvelope_anti`: the envelope decreases in `γ`.
* `ConvexAnalysis.IsProxAt.moreauEnvelope_eq`: a proximal point of `γ f` at `x` attains the
  envelope; `IsProxAt.moreauEnvelope_le_add_inner`: the descent inequality
  `e y ≤ e x + ⟪(x - p) / γ, y - x⟫ + ‖y - x‖² / (2γ)`.
* `ConvexAnalysis.HasSubgradientAt.hasSubgradientAt_moreauEnvelope`: if `(x - p) / γ ∈ ∂f p`, it is
  a subgradient of the envelope at `x`.
* `ConvexAnalysis.fenchelConjugate_moreauEnvelope`: `(e_γ f)* = f* + γ ‖·‖² / 2`.
* `ConvexAnalysis.HasSubgradientAt.moreauEnvelope_add_moreauEnvelope_fenchelConjugate`: **Moreau's
  identity** `e₁ f x + e₁ f* x = ‖x‖² / 2`.

For proper lower semicontinuous convex `f`, `γ > 0` and complete `H`, with
`prox_{γf} = prox (fun y ↦ (γ : EReal) * f y)`:

* `ConvexAnalysis.ConvexFun.moreauEnvelope_eq`: the infimum is attained at `prox_{γf} x`; the
  envelope is real valued (`ConvexFun.toReal_moreauEnvelope`).
* `ConvexAnalysis.ConvexFun.convexFun_moreauEnvelope`, `convexOn_moreauEnvelope`: it is convex.
* `ConvexAnalysis.ConvexFun.hasGradientAt_moreauEnvelope`: it is Fréchet differentiable with
  gradient `(x - prox_{γf} x) / γ` (`gradient_moreauEnvelope`), which is `γ⁻¹`-Lipschitz
  (`lipschitzWith_gradient_moreauEnvelope`); so the envelope is `C¹`.
* `ConvexAnalysis.ConvexFun.isMinOn_moreauEnvelope_iff`: `e_γ f` and `f` have the same minimizers;
  `ConvexFun.moreauEnvelope_eq_self_iff`: `e_γ f x = f x` iff `x` minimizes `f`.

## Implementation notes

Differentiability follows from a sandwich: with `p = prox_{γf} x` and `g = (x - p) / γ`,
`0 ≤ e (x + h) - e x - ⟪g, h⟫ ≤ ‖h‖² / (2γ)`. The upper bound is the descent inequality (`p` is a
candidate at `x + h`), the lower bound says that `g` is a subgradient of the envelope. Convexity
follows from the existence of subgradients everywhere: then `e** = e`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 12, 13 and 14.

## Tags

Moreau envelope, Moreau–Yosida regularization, proximal operator, Moreau's identity,
infimal convolution, smoothing
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {γ : ℝ}

/-- The **Moreau envelope** `e_γ f x = ⨅ y, f y + ‖y - x‖² / (2γ)` [BC, Definition 12.20][BC]. It is
meant for `γ > 0`; for `γ = 0` Lean's `a / 0 = 0` makes it the constant `⨅ y, f y`. -/
noncomputable def moreauEnvelope (γ : ℝ) (f : H → EReal) (x : H) : EReal :=
  ⨅ y, f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)

section General

omit [InnerProductSpace ℝ H]

/-- Every `y` gives an upper bound for the envelope at `x`. -/
theorem moreauEnvelope_le_add (γ : ℝ) (f : H → EReal) (x y : H) :
    moreauEnvelope γ f x ≤ f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
  iInf_le (fun y ↦ f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal)) y

/-- The envelope lies below the function. -/
theorem moreauEnvelope_le (γ : ℝ) (f : H → EReal) (x : H) : moreauEnvelope γ f x ≤ f x := by
  simpa using moreauEnvelope_le_add γ f x x

/-- The envelope has the same infimum as the function, for `γ ≥ 0`. -/
theorem iInf_moreauEnvelope (hγ : 0 ≤ γ) (f : H → EReal) :
    ⨅ x, moreauEnvelope γ f x = ⨅ x, f x := by
  refine le_antisymm (iInf_mono fun x ↦ moreauEnvelope_le γ f x)
    (le_iInf fun x ↦ le_iInf fun y ↦ ?_)
  exact (iInf_le f y).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

/-- The envelope decreases as `γ` grows. -/
theorem moreauEnvelope_anti {γ₁ γ₂ : ℝ} (h₁ : 0 < γ₁) (h : γ₁ ≤ γ₂) (f : H → EReal) (x : H) :
    moreauEnvelope γ₂ f x ≤ moreauEnvelope γ₁ f x :=
  iInf_mono fun y ↦ add_le_add le_rfl (EReal.coe_le_coe_iff.2
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))

/-- The envelope is finite above if `f` is somewhere finite. -/
theorem moreauEnvelope_lt_top {z : H} (hz : f z < ⊤) (x : H) : moreauEnvelope γ f x < ⊤ :=
  (moreauEnvelope_le_add γ f x z).trans_lt (EReal.add_lt_top hz.ne (EReal.coe_ne_top _))

/-- Minimizers of `f` minimize the envelope, for `γ ≥ 0`. -/
theorem isMinOn_moreauEnvelope_of_isMinOn {x : H} (hγ : 0 ≤ γ) (h : IsMinOn f univ x) :
    IsMinOn (moreauEnvelope γ f) univ x := by
  intro y _
  refine (moreauEnvelope_le γ f x).trans (le_iInf fun z ↦ ?_)
  exact (h (mem_univ z)).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

/-- A proximal point of `γ f` at `x` attains the envelope, for every `f`. -/
theorem IsProxAt.moreauEnvelope_eq {p x : H} (hγ : 0 < γ)
    (h : IsProxAt (fun y ↦ (γ : EReal) * f y) p x) :
    moreauEnvelope γ f x = f p + ((‖p - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
  le_antisymm (moreauEnvelope_le_add γ f x p) (le_iInf ((isProxAt_const_mul_iff_forall hγ).1 h))

end General

/-- **Descent inequality**, for every `f`: if `p` is a proximal point of `γ f` at `x`, then
`e y ≤ e x + ⟪(x - p) / γ, y - x⟫ + ‖y - x‖² / (2γ)`. -/
theorem IsProxAt.moreauEnvelope_le_add_inner {p x : H} (hγ : 0 < γ)
    (h : IsProxAt (fun y ↦ (γ : EReal) * f y) p x) (y : H) :
    moreauEnvelope γ f y ≤ moreauEnvelope γ f x +
      ((⟪γ⁻¹ • (x - p), y - x⟫_ℝ + ‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
  rw [h.moreauEnvelope_eq hγ, add_assoc, ← EReal.coe_add]
  refine (moreauEnvelope_le_add γ f y p).trans_eq ?_
  congr 2
  rw [show p - y = (p - x) - (y - x) by abel, norm_sub_sq_real, real_inner_smul_left,
    show x - p = -(p - x) by abel, inner_neg_left]
  field_simp
  ring

/-- If `(x - p) / γ ∈ ∂f p`, it is a subgradient of the envelope at `x`, for every `f`. -/
theorem HasSubgradientAt.hasSubgradientAt_moreauEnvelope {p x : H} (hγ : 0 < γ)
    (h : HasSubgradientAt f (γ⁻¹ • (x - p)) p) :
    HasSubgradientAt (moreauEnvelope γ f) (γ⁻¹ • (x - p)) x := by
  obtain ⟨r, hr⟩ := h.exists_coe
  have hle := (hasSubgradientAt_iff_of_eq_coe hr).1 h
  have hex : moreauEnvelope γ f x = ((r + ‖p - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
    refine le_antisymm ((moreauEnvelope_le_add γ f x p).trans_eq (by rw [hr, ← EReal.coe_add]))
      (le_iInf fun z ↦ ((add_le_add (hle z) le_rfl).trans' ?_))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have : 0 ≤ ‖z - x - (p - x)‖ ^ 2 / (2 * γ) := by positivity
    rw [show z - x - (p - x) = z - p by abel] at this
    rw [show z - x = (z - p) + (p - x) by abel, norm_add_sq_real, real_inner_smul_right,
      show x - p = -(p - x) by abel, inner_neg_right, real_inner_comm]
    field_simp
    nlinarith [this]
  rw [hasSubgradientAt_iff_of_eq_coe hex]
  intro y
  refine le_iInf fun z ↦ (add_le_add (hle z) le_rfl).trans' ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have : 0 ≤ ‖(z - p) - (y - x)‖ ^ 2 / (2 * γ) := by positivity
  have e1 : z - y = ((z - p) - (y - x)) + (p - x) := by abel
  rw [e1, norm_add_sq_real]
  rw [norm_sub_sq_real] at this
  simp only [real_inner_smul_right, show x - p = -(p - x) by abel, inner_neg_right,
    inner_sub_left, inner_sub_right, real_inner_comm (p - x)] at *
  field_simp at this ⊢
  nlinarith [this]

/-- The conjugate of the Moreau envelope: `(e_γ f)* = f* + γ ‖·‖² / 2`, for every `f` and `γ > 0`
[BC, Proposition 13.24][BC] (there for `f` with values in `]-∞, +∞]`). -/
theorem fenchelConjugate_moreauEnvelope (hγ : 0 < γ) (f : H → EReal) (u : H) :
    fenchelConjugate (moreauEnvelope γ f) u =
      fenchelConjugate f u + ((γ * ‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · -- `⟪x, u⟫ - e x ≤ f* u + c`
    rw [ereal_sub_le_comm, ereal_sub_add_coe]
    refine le_iInf fun y ↦ ?_
    have hFY : ((⟪y, u⟫_ℝ : ℝ) : EReal) - fenchelConjugate f u ≤ f y :=
      ereal_sub_le_comm.1 (inner_sub_le_fenchelConjugate f y u)
    have hY : ⟪x, u⟫_ℝ - γ * ‖u‖ ^ 2 / 2 - ‖y - x‖ ^ 2 / (2 * γ) ≤ ⟪y, u⟫_ℝ := by
      have := sq_nonneg ‖(y - x) + γ • u‖
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, real_inner_smul_right,
        inner_sub_left] at this
      rw [sub_le_comm, le_div_iff₀ (by positivity)]
      linarith
    calc ((⟪x, u⟫_ℝ : ℝ) : EReal) - ((γ * ‖u‖ ^ 2 / 2 : ℝ) : EReal) - fenchelConjugate f u
        = (((⟪x, u⟫_ℝ - γ * ‖u‖ ^ 2 / 2 - ‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) -
            fenchelConjugate f u) + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
          rw [ereal_sub_add_eq_add_sub, ← EReal.coe_add, ← EReal.coe_sub]
          congr 3
          ring
      _ ≤ f y + ((‖y - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
          refine add_le_add ((EReal.sub_le_sub (EReal.coe_le_coe_iff.2 hY) le_rfl).trans hFY)
            le_rfl
  · rw [fenchelConjugate, ereal_iSup_add_coe]
    refine iSup_le fun y ↦ ?_
    refine le_trans ?_ (inner_sub_le_fenchelConjugate _ (y + γ • u) u)
    refine le_trans ?_ (EReal.sub_le_sub le_rfl (moreauEnvelope_le_add γ f (y + γ • u) y))
    rw [ereal_sub_add_coe, ereal_sub_add_eq_add_sub, ← EReal.coe_sub]
    refine EReal.sub_le_sub (le_of_eq ?_) le_rfl
    rw [← EReal.coe_add]
    congr 1
    rw [show y - (y + γ • u) = -(γ • u) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- With `γ = 1`: if `x - p ∈ ∂f p`, the envelope at `x` is attained at `p`, for every `f`. -/
theorem HasSubgradientAt.moreauEnvelope_one_eq {p x : H} (h : HasSubgradientAt f (x - p) p) :
    moreauEnvelope 1 f x = f p + ((‖p - x‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm ((moreauEnvelope_le_add 1 f x p).trans_eq (by norm_num))
    (le_iInf fun y ↦ ?_)
  have := h.isProxAt y
  simpa using this

/-- **Moreau's identity** `e₁ f x + e₁ f* x = ‖x‖² / 2` [BC, Theorem 14.3][BC], at every `x` with
`x - p ∈ ∂f p` for some `p`, for every `f`. [BC] states it at every `x` for proper lower
semicontinuous convex `f`; this pointwise form implies it. -/
theorem HasSubgradientAt.moreauEnvelope_add_moreauEnvelope_fenchelConjugate {p x : H}
    (h : HasSubgradientAt f (x - p) p) :
    moreauEnvelope 1 f x + moreauEnvelope 1 (fenchelConjugate f) x =
      ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  have h' : HasSubgradientAt (fenchelConjugate f) (x - (x - p)) (x - p) := by
    rw [sub_sub_cancel]
    exact h.hasSubgradientAt_fenchelConjugate
  have hFY := h.isProper.hasSubgradientAt_iff_add_fenchelConjugate_eq.1 h
  obtain ⟨r, hr⟩ := h.exists_coe
  obtain ⟨s, hs⟩ := h'.exists_coe
  rw [h.moreauEnvelope_one_eq, h'.moreauEnvelope_one_eq, hr, hs, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  rw [hr, hs, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hFY
  rw [show x - p - x = -p by abel, norm_neg]
  have e : ‖x‖ ^ 2 = ‖p + (x - p)‖ ^ 2 := by rw [add_sub_cancel]
  rw [e, norm_add_sq_real, norm_sub_rev p x]
  linarith

/-- `e_γ f x = f x` iff `x` minimizes `f`, for proper convex `f`. -/
theorem ConvexFun.moreauEnvelope_eq_self_iff (hf : ConvexFun f) (hp : IsProper f) (hγ : 0 < γ)
    {x : H} : moreauEnvelope γ f x = f x ↔ IsMinOn f univ x := by
  constructor
  · intro h
    have hx : IsProxAt (fun y ↦ (γ : EReal) * f y) x x := by
      rw [isProxAt_const_mul_iff_forall hγ]
      intro y
      simpa [← h] using moreauEnvelope_le_add γ f x y
    have := (isProxAt_const_mul_iff_hasSubgradientAt hf hp hγ).1 hx
    rw [sub_self, smul_zero] at this
    exact (hp.zero_mem_subdifferential_iff).1 this
  · intro h
    refine le_antisymm (moreauEnvelope_le γ f x) (le_iInf fun y ↦ ?_)
    exact (h (mem_univ y)).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

section Envelope

variable [CompleteSpace H] (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f)
  (hγ : 0 < γ)
include hf hlsc hp hγ

omit hp in
/-- The infimum in the Moreau envelope is attained at `prox_{γf} x`
[BC, Definition 12.23, Remark 12.24][BC]. -/
theorem ConvexFun.moreauEnvelope_eq (x : H) :
    moreauEnvelope γ f x = f (prox (fun y ↦ (γ : EReal) * f y) x) +
      ((‖prox (fun y ↦ (γ : EReal) * f y) x - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
  ((hf.const_mul hγ.le).isProxAt_prox (lowerSemicontinuous_const_mul hlsc hγ.le) x
    ).moreauEnvelope_eq hγ

private theorem apply_prox_const_mul_eq_coe (x : H) :
    f (prox (fun y ↦ (γ : EReal) * f y) x) =
      ((f (prox (fun y ↦ (γ : EReal) * f y) x)).toReal : EReal) := by
  have h := ((hf.const_mul hγ.le).isProxAt_prox (lowerSemicontinuous_const_mul hlsc hγ.le) x
    ).lt_top (hp.const_mul hγ)
  exact (EReal.coe_toReal ((coe_mul_lt_top_iff hγ).1 h).ne (hp.ne_bot _)).symm

/-- The Moreau envelope is real valued. -/
theorem ConvexFun.moreauEnvelope_eq_coe (x : H) :
    moreauEnvelope γ f x = (((moreauEnvelope γ f x).toReal : ℝ) : EReal) := by
  rw [hf.moreauEnvelope_eq hlsc hγ x, apply_prox_const_mul_eq_coe hf hlsc hp hγ x,
    ← EReal.coe_add, EReal.toReal_coe]

/-- The value of the envelope as a real number: `f (prox_{γf} x) + ‖prox_{γf} x - x‖² / (2γ)`. -/
theorem ConvexFun.toReal_moreauEnvelope (x : H) :
    (moreauEnvelope γ f x).toReal = (f (prox (fun y ↦ (γ : EReal) * f y) x)).toReal +
      ‖prox (fun y ↦ (γ : EReal) * f y) x - x‖ ^ 2 / (2 * γ) := by
  rw [hf.moreauEnvelope_eq hlsc hγ x, apply_prox_const_mul_eq_coe hf hlsc hp hγ x,
    ← EReal.coe_add]
  simp only [EReal.toReal_coe]

/-- `(x - prox_{γf} x) / γ ∈ ∂(e_γ f) x`. -/
theorem ConvexFun.hasSubgradientAt_moreauEnvelope (x : H) :
    HasSubgradientAt (moreauEnvelope γ f)
      (γ⁻¹ • (x - prox (fun y ↦ (γ : EReal) * f y) x)) x :=
  ((hf.prox_const_mul_eq_iff hlsc hp hγ).1 rfl).hasSubgradientAt_moreauEnvelope hγ

/-- The Moreau envelope is convex [BC, Proposition 12.11][BC]: it has a subgradient everywhere, so
it equals its biconjugate. -/
theorem ConvexFun.convexFun_moreauEnvelope : ConvexFun (moreauEnvelope γ f) := by
  have e : fenchelConjugate (fenchelConjugate (moreauEnvelope γ f)) = moreauEnvelope γ f :=
    funext fun x ↦ (hf.hasSubgradientAt_moreauEnvelope hlsc hp hγ x
      ).fenchelConjugate_fenchelConjugate_apply
  exact e ▸ convexFun_fenchelConjugate _

/-- The Moreau envelope is convex, as a real valued function. -/
theorem ConvexFun.convexOn_moreauEnvelope :
    ConvexOn ℝ univ (fun y ↦ (moreauEnvelope γ f y).toReal) := by
  rw [← convexFun_coe_iff]
  convert hf.convexFun_moreauEnvelope hlsc hp hγ using 1
  funext x
  exact hf.moreauEnvelope_eq_coe hlsc hp hγ x |>.symm

/-- The Moreau envelope is Fréchet differentiable with gradient `(x - prox_{γf} x) / γ`
[BC, Proposition 12.30][BC]. -/
theorem ConvexFun.hasGradientAt_moreauEnvelope (x : H) :
    HasGradientAt (fun y ↦ (moreauEnvelope γ f y).toReal)
      (γ⁻¹ • (x - prox (fun y ↦ (γ : EReal) * f y) x)) x := by
  have hc := fun y ↦ hf.moreauEnvelope_eq_coe hlsc hp hγ y
  have hU := (hf.const_mul hγ.le).isProxAt_prox (lowerSemicontinuous_const_mul hlsc hγ.le) x
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : H ↦ ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (1 / (2 * γ)) (Eventually.of_forall fun h ↦ ?_)
  have hl := (hf.hasSubgradientAt_moreauEnvelope hlsc hp hγ x).le (x + h)
  have hu := hU.moreauEnvelope_le_add_inner hγ (x + h)
  rw [hc x, hc (x + h), ← EReal.coe_add, EReal.coe_le_coe_iff] at hl hu
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le, norm_pow, norm_norm]
  simp only [add_sub_cancel_left] at hl hu
  rw [real_inner_comm] at hl
  have h0 : 0 ≤ 1 / (2 * γ) * ‖h‖ ^ 2 := by positivity
  rw [one_div_mul_eq_div]
  rw [one_div_mul_eq_div] at h0
  constructor <;> linarith

/-- The gradient of the Moreau envelope as a function. -/
theorem ConvexFun.gradient_moreauEnvelope :
    gradient (fun y ↦ (moreauEnvelope γ f y).toReal) =
      fun x ↦ γ⁻¹ • (x - prox (fun y ↦ (γ : EReal) * f y) x) :=
  funext fun x ↦ (hf.hasGradientAt_moreauEnvelope hlsc hp hγ x).gradient

/-- The gradient of the Moreau envelope is `γ⁻¹`-Lipschitz [BC, Proposition 12.30][BC]. -/
theorem ConvexFun.lipschitzWith_gradient_moreauEnvelope :
    LipschitzWith ⟨γ⁻¹, (inv_pos.2 hγ).le⟩ (gradient fun y ↦ (moreauEnvelope γ f y).toReal) := by
  rw [hf.gradient_moreauEnvelope hlsc hp hγ]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  exact mul_le_mul_of_nonneg_left ((hf.const_mul hγ.le).norm_sub_prox_sub_sub_prox_le
    (lowerSemicontinuous_const_mul hlsc hγ.le) (hp.const_mul hγ) x y) (inv_nonneg.2 hγ.le)

/-- The Moreau envelope is continuously differentiable. -/
theorem ConvexFun.contDiff_one_moreauEnvelope :
    ContDiff ℝ 1 (fun y ↦ (moreauEnvelope γ f y).toReal) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hf.hasGradientAt_moreauEnvelope hlsc hp hγ x).differentiableAt, ?_⟩
  have : fderiv ℝ (fun y ↦ (moreauEnvelope γ f y).toReal) =
      fun x ↦ InnerProductSpace.toDual ℝ H
        (gradient (fun y ↦ (moreauEnvelope γ f y).toReal) x) := by
    funext x
    simp [gradient]
  rw [this]
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (hf.lipschitzWith_gradient_moreauEnvelope hlsc hp hγ).continuous

/-- The Moreau envelope and `f` have the same minimizers. -/
theorem ConvexFun.isMinOn_moreauEnvelope_iff {x : H} :
    IsMinOn (moreauEnvelope γ f) univ x ↔ IsMinOn f univ x := by
  refine ⟨fun h ↦ ?_, isMinOn_moreauEnvelope_of_isMinOn hγ.le⟩
  set p := prox (fun y ↦ (γ : EReal) * f y) x
  have hs := (hf.prox_const_mul_eq_iff hlsc hp hγ).1 (rfl : p = p)
  obtain ⟨r, hr⟩ := hs.exists_coe
  have h1 := (h (mem_univ p)).trans (moreauEnvelope_le γ f p)
  rw [hf.moreauEnvelope_eq hlsc hγ x, hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  have h2 : ‖p - x‖ ^ 2 / (2 * γ) ≤ 0 := by linarith
  have h3 : p = x := by
    have : ‖p - x‖ ^ 2 ≤ 0 := by
      rwa [div_le_iff₀ (by positivity), zero_mul] at h2
    rw [← sub_eq_zero, ← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  rw [h3, sub_self, smul_zero] at hs
  exact hp.zero_mem_subdifferential_iff.1 hs

omit hγ in
/-- **Moreau's identity** for proper lower semicontinuous convex `f`, at every `x`. -/
theorem ConvexFun.moreauEnvelope_add_moreauEnvelope_fenchelConjugate (x : H) :
    moreauEnvelope 1 f x + moreauEnvelope 1 (fenchelConjugate f) x =
      ((‖x‖ ^ 2 / 2 : ℝ) : EReal) :=
  (hf.hasSubgradientAt_prox hlsc hp x).moreauEnvelope_add_moreauEnvelope_fenchelConjugate

end Envelope

end ConvexAnalysis
