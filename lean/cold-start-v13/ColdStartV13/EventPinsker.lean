/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted excerpt from TauCetiProject/TauCeti, v4.37.0, revision
8da081f38942c3b2b4930ac863f772106d6ef9d8, under Apache-2.0.
TauCeti/InformationTheory/KullbackLeibler/Pinsker.lean
Retain the event theorem only. Use the local variational port instead of
the full library. Replace the general Hoeffding lemma with a direct Bernoulli
calculation; add the event-TV corollary in v13's convention.
-/
import ColdStartV13.Reuse.TauCeti.EntropyDual
import ColdStartV13.TVTransfer
import ColdStartV13.BernoulliMGF

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ColdStartV13.TauCetiPort

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- **Pinsker's inequality for events**, with natural logarithms. The extended-valued right
side includes infinite relative entropy, without an absolute-continuity hypothesis. -/
theorem two_mul_sq_measureReal_sub_le_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (2 * (μ.real s - ν.real s) ^ 2) ≤ klDiv μ ν := by
  let t := 4 * (μ.real s - ν.real s)
  let f : α → ℝ := s.indicator (fun _ ↦ t)
  have hf : Integrable f μ := (integrable_const t).indicator hs
  have hfg : (fun x ↦ exp (f x)) = fun x ↦ 1 + s.indicator (fun _ ↦ exp t - 1) x := by
    ext x
    by_cases hx : x ∈ s <;> simp [f, hx]
  have hg : Integrable (s.indicator fun _ ↦ exp t - 1) ν :=
    (integrable_const _).indicator hs
  have hef : Integrable (fun x ↦ exp (f x)) ν := by
    rw [hfg]
    exact (integrable_const _).add hg
  have hq : ν.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans (by simp)
  have hmgf := bernoulli_log_mgf_le (q := ν.real s) measureReal_nonneg hq t
  have hDV := ofReal_integral_sub_log_integral_exp_le_klDiv hf hef
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  rw [hfg, integral_add (integrable_const 1) hg, integral_const, integral_indicator_const (exp t - 1) hs,
    probReal_univ, smul_eq_mul, smul_eq_mul, one_mul,
    show 1 + ν.real s * (exp t - 1) = 1 - ν.real s + ν.real s * exp t by ring]
  unfold f
  rw [integral_indicator_const _ hs, smul_eq_mul]
  dsimp [t] at *
  linarith

end ColdStartV13.TauCetiPort

namespace ColdStartV13.TVTransfer

/-- Sharp Pinsker bound with v13's event-TV convention (no factor of two). -/
theorem eventTV_le_sqrt_of_klDiv_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 ≤ r) (h : klDiv μ ν ≤ ENNReal.ofReal r) :
    eventTV μ ν ≤ Real.sqrt (r / 2) := by
  apply eventTV_le_of_eventDiff_le
  intro s hs
  have hsq := (ENNReal.ofReal_le_ofReal_iff hr).mp
    ((TauCetiPort.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs).trans h)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

end ColdStartV13.TVTransfer
