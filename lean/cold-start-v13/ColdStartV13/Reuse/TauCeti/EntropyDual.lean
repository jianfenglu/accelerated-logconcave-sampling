/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted excerpts from TauCetiProject/TauCeti, v4.37.0, revision
8da081f38942c3b2b4930ac863f772106d6ef9d8, under Apache-2.0.
TauCeti/InformationTheory/KullbackLeibler/Variational.lean
Only the two lower bounds and their prerequisites are retained; local namespace
and minimal imports for the Lean 4.34.1 build.
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic

open MeasureTheory Real InformationTheory Filter Set
open scoped ENNReal

namespace ColdStartV13.TauCetiPort

/-- The **Fenchel–Young inequality** for `klFun`: the convex conjugate of
`klFun x = x log x + 1 - x` on `[0, ∞)` is `y ↦ exp y - 1`. -/
theorem mul_sub_exp_sub_one_le_klFun {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * y - (exp y - 1) ≤ klFun x := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl | hx
  · simp [(exp_pos y).le]
  · -- `exp (y - log x) ≥ 1 + y - log x`, multiplied by `x`.
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log x)) hx.le
    rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at h
    linarith

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

/-- For `μ ≪ ν`, the variational objective with the truncated exponential `s.indicator (exp ∘ f)`
is a single `ν`-integral against the density. -/
theorem integral_sub_integral_indicator_exp_sub_one_eq [SigmaFinite μ]
    [IsFiniteMeasure ν] {s : Set α} (hμν : μ ≪ ν) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) :
    ∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν =
      ∫ x, ((μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1)) ∂ν := by
  have hef' : Integrable (fun x ↦ s.indicator (fun x ↦ exp (f x)) x - 1) ν :=
    hef.sub (integrable_const 1)
  rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hμν).2 hf) hef',
    integral_toReal_rnDeriv_mul hμν]

/-- Off `s` the density vanishes, so the integrand of the truncated variational objective is
`1 = klFun 0` there; on `s` it is bounded by the Fenchel–Young inequality. -/
theorem ae_mul_sub_indicator_exp_sub_one_le_klFun {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1) ≤
      klFun (μ.rnDeriv ν x).toReal := by
  have hs' : ∀ᵐ x ∂ν.withDensity (μ.rnDeriv ν), x ∈ s :=
    Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le μ ν) hs
  filter_upwards [(ae_withDensity_iff (Measure.measurable_rnDeriv μ ν)).1 hs'] with x hx
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    exact mul_sub_exp_sub_one_le_klFun ENNReal.toReal_nonneg _
  · simp [Set.indicator_of_notMem hxs, not_ne_iff.1 (mt hx hxs), klFun_zero]

/-- **Variational lower bound with a truncated exponential.** If `μ` is concentrated on `s`,
then `∫ f dμ - ∫ (s.indicator (exp ∘ f) - 1) dν ≤ klDiv μ ν`. The truncation reads `f` as `-∞`
off `s`, where `exp (-∞) = 0`. -/
theorem ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν) ≤
      klDiv μ ν := by
  by_cases h : klDiv μ ν = ∞
  · simp [h]
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 h
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hμν, hllr⟩,
    integral_sub_integral_indicator_exp_sub_one_eq hμν hf hef]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae
    (((integrable_toReal_rnDeriv_mul_iff hμν).2 hf).sub (hef.sub (integrable_const 1)))
    ((integrable_klFun_rnDeriv_iff hμν).2 hllr) (ae_mul_sub_indicator_exp_sub_one_le_klFun hs))

/-- **Variational lower bound** for relative entropy between finite measures, with the mass
correction built in: `∫ f dμ - ∫ (exp f - 1) dν ≤ klDiv μ ν`. -/
theorem ofReal_integral_sub_integral_exp_sub_one_le_klDiv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Integrable f μ) (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν) ≤ klDiv μ ν := by
  simpa only [indicator_univ] using
    ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv (s := univ)
      (ae_of_all _ (mem_univ ·)) hf (by simpa only [indicator_univ] using hef)

/-- The **Donsker–Varadhan lower bound** (Gibbs variational inequality) for probability measures:
`∫ f dμ - log ∫ exp f dν ≤ klDiv μ ν`. -/
theorem ofReal_integral_sub_log_integral_exp_le_klDiv [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hf : Integrable f μ) (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν)) ≤ klDiv μ ν := by
  set Z := ∫ x, exp (f x) ∂ν
  have hZ : 0 < Z := integral_exp_pos hef
  have hexp : (fun x ↦ exp (f x - log Z)) = fun x ↦ exp (f x) / Z := by
    ext x; rw [exp_sub, exp_log hZ]
  have hef' : Integrable (fun x ↦ exp (f x - log Z)) ν := hexp ▸ hef.div_const Z
  have hf' : Integrable (fun x ↦ f x - log Z) μ := hf.sub (integrable_const _)
  convert ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf' hef' using 2
  rw [integral_sub hf (integrable_const _), integral_sub hef' (integrable_const _), hexp,
    integral_div, div_self hZ.ne']
  simp

end ColdStartV13.TauCetiPort
