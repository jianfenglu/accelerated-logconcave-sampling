/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted from TauCetiProject/TauCeti v4.37.0 (Apache-2.0), revision
8da081f38942c3b2b4930ac863f772106d6ef9d8:
TauCeti/InformationTheory/KullbackLeibler/Variational.lean.
This module retains only the bounded-continuous variational formula and
joint weak lower semicontinuity, using the previously ported EntropyDual.
-/
import ColdStartV13.Reuse.TauCeti.EntropyDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Lower semicontinuity of canonical relative entropy -/

open MeasureTheory Real InformationTheory Filter Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace ColdStartV13.TauCetiPort

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

/-- Off the absolutely continuous case, the objectives along `n • 1_s`, for a `ν`-null measurable
set `s` of positive `μ`-measure, are unbounded. -/
private lemma exists_seq_of_not_absolutelyContinuous [IsFiniteMeasure μ]
    (hμν : ¬ μ ≪ ν) :
    ∃ g : ℕ → α → ℝ, (∀ n, Measurable (g n)) ∧ (∀ n, ∃ C, ∀ x, |g n x| ≤ C) ∧
      klDiv μ ν ≤ ⨆ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν) := by
  obtain ⟨t, ht, hνt, hμt⟩ : ∃ t, MeasurableSet t ∧ ν t = 0 ∧ μ t ≠ 0 := by
    by_contra! h
    exact hμν (.mk h)
  replace hμt : 0 < μ.real t := ENNReal.toReal_pos hμt (measure_ne_top μ t)
  refine ⟨fun n ↦ t.indicator fun _ ↦ (n : ℝ), fun n ↦ measurable_const.indicator ht,
    fun n ↦ ⟨n, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ t <;> simp [hx]
  rw [klDiv_of_not_ac hμν]
  refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
  obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / μ.real t)
  refine le_trans ?_ (le_iSup _ n)
  have hν0 : ∀ᵐ x ∂ν, exp (t.indicator (fun _ ↦ (n : ℝ)) x) - 1 = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνt] with x hx
    simp [hx]
  rw [integral_congr_ae hν0, integral_zero, sub_zero, integral_indicator_const _ ht,
    smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by rwa [div_le_iff₀ hμt, mul_comm] at hn)

/-- The density `r` clamped to `[(n + 1)⁻¹, n + 1]`, which lies between `1` and `r`. -/
private lemma clamp_spec (r : ℝ) (n : ℕ) :
    0 < max (min r (n + 1)) (1 / (n + 1)) ∧
      0 ≤ (max (min r (n + 1)) (1 / (n + 1)) - 1) * (r - max (min r (n + 1)) (1 / (n + 1))) ∧
      |log (max (min r (n + 1)) (1 / (n + 1)))| ≤ log (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ n + 1 := by simp
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 hn1
  set c := max (min r (n + 1)) (1 / (n + 1)) with hc
  have hc0 : 0 < c := lt_max_of_lt_right (by positivity)
  have hcle : c ≤ n + 1 := max_le (min_le_right _ _) (hinv.trans hn1)
  have hcge : 1 / ((n : ℝ) + 1) ≤ c := le_max_right _ _
  refine ⟨hc0, ?_, abs_le.2 ⟨?_, log_le_log hc0 hcle⟩⟩
  · rcases le_or_gt 1 r with h1 | h1
    · have hmin : 1 ≤ min r (n + 1) := le_min h1 hn1
      rw [hc, max_eq_left (hinv.trans hmin)]
      exact mul_nonneg (by linarith) (by linarith [min_le_left r (n + 1)])
    · rw [hc, min_eq_left (h1.le.trans hn1)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [max_le h1.le hinv])
        (by linarith [le_max_left r (1 / (n + 1))])
  · have := log_le_log (by positivity) hcge
    rw [one_div, log_inv] at this
    linarith

/-- `r log c - (c - 1) ≥ 0` when `c > 0` lies between `1` and `r`. -/
private lemma mul_log_sub_sub_one_nonneg {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (h : 0 ≤ (c - 1) * (r - c)) : 0 ≤ r * log c - (c - 1) := by
  have h1 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hc) hr
  have h2 : r * (1 - c⁻¹) - (c - 1) = (c - 1) * (r - c) / c := by field_simp
  have h3 : 0 ≤ (c - 1) * (r - c) / c := div_nonneg h hc.le
  linarith

/-- The clamped densities converge to `r`. -/
private lemma tendsto_clamp {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ max (min r (n + 1)) (1 / (n + 1))) atTop (𝓝 r) := by
  have hmin : Tendsto (fun n : ℕ ↦ min r (n + 1)) atTop (𝓝 r) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈r⌉₊).mono fun n hn ↦
      (min_eq_left ((Nat.le_ceil r).trans (by exact_mod_cast hn.trans (Nat.le_succ n)))).symm
  simpa [max_eq_left hr] using hmin.max (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The objectives along the logarithms of the clamped densities `dμ/dν` converge to
`klDiv μ ν`, by Fatou's lemma; only the resulting inequality is recorded. Together with the
non-absolutely-continuous case, every finite pair has a sequence of bounded measurable functions
whose objectives reach `klDiv μ ν`. -/
private lemma exists_seq_klDiv_le_iSup [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ g : ℕ → α → ℝ, (∀ n, Measurable (g n)) ∧ (∀ n, ∃ C, ∀ x, |g n x| ≤ C) ∧
      klDiv μ ν ≤ ⨆ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν) := by
  by_cases hμν : μ ≪ ν
  swap; · exact exists_seq_of_not_absolutelyContinuous hμν
  set ρ : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x ↦ ENNReal.toReal_nonneg
  set c : ℕ → α → ℝ := fun n x ↦ max (min (ρ x) (n + 1)) (1 / (n + 1))
  have hcm : ∀ n, Measurable (c n) := fun n ↦
    (hρ.min measurable_const).max measurable_const
  set g : ℕ → α → ℝ := fun n x ↦ log (c n x)
  have hgm : ∀ n, Measurable (g n) := fun n ↦ (hcm n).log
  have hgC : ∀ n x, |g n x| ≤ log (n + 1) := fun n x ↦ (clamp_spec (ρ x) n).2.2
  refine ⟨g, hgm, fun n ↦ ⟨_, hgC n⟩, ?_⟩
  -- The integrand of the `n`-th objective against `ν`, which is nonnegative.
  set h : ℕ → α → ℝ := fun n x ↦ ρ x * log (c n x) - (c n x - 1)
  have hh0 : ∀ n x, 0 ≤ h n x := fun n x ↦
    mul_log_sub_sub_one_nonneg (hρ0 x) (clamp_spec (ρ x) n).1 (clamp_spec (ρ x) n).2.1
  have hval : ∀ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (h n x) ∂ν := fun n ↦ by
    -- `g n` lies in `[-log (n + 1), log (n + 1)]`, so it and its exponential are integrable.
    have hgi : Integrable (g n) μ :=
      .of_mem_Icc _ _ (hgm n).aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hgC n x))
    have hegi' : Integrable (fun x ↦ exp (g n x)) ν := .of_mem_Icc 0 _ (hgm n).exp.aemeasurable
      (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (le_of_abs_le (hgC n x))⟩)
    have heq : (fun x ↦ ρ x * g n x - (exp (g n x) - 1)) = h n := by
      ext x
      simp only [h, g]
      rw [exp_log (show 0 < c n x from (clamp_spec (ρ x) n).1)]
    have hobj := integral_sub_integral_indicator_exp_sub_one_eq (s := univ) hμν hgi
      (by simpa only [indicator_univ] using hegi')
    simp only [indicator_univ] at hobj
    rw [hobj, heq,
      ofReal_integral_eq_lintegral_ofReal (heq ▸
        ((integrable_toReal_rnDeriv_mul_iff hμν).2 hgi).sub
          (hegi'.sub (integrable_const 1))) (ae_of_all _ (hh0 n))]
  -- Pointwise, the integrands converge to `klFun ρ`.
  have hlim : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (h n x)) atTop
      (𝓝 (ENNReal.ofReal (klFun (ρ x)))) := fun x ↦ by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    rw [klFun_apply, show ρ x * log (ρ x) + 1 - ρ x = ρ x * log (ρ x) - (ρ x - 1) by ring]
    refine Tendsto.sub ?_ ((tendsto_clamp (hρ0 x)).sub_const 1)
    rcases (hρ0 x).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact ((continuousAt_log h0.ne').tendsto.comp (tendsto_clamp (hρ0 x))).const_mul _
  calc klDiv μ ν = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (h n x)) atTop ∂ν := by
        rw [klDiv_eq_lintegral_klFun_of_ac hμν]
        exact lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (h n x) ∂ν) atTop :=
        lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
          ((hρ.mul (hcm n).log).sub ((hcm n).sub_const 1))
    _ ≤ ⨆ n, ∫⁻ x, ENNReal.ofReal (h n x) ∂ν := le_trans liminf_le_limsup limsup_le_iSup
    _ = _ := by simp_rw [hval]


section Topological

variable [TopologicalSpace α]

section Normal

variable [NormalSpace α] [BorelSpace α]

/-- A bounded measurable function `f ≤ C` is approximated, in the variational objective, by a
bounded continuous function: approximate `f` in `L¹(μ + ν)` and truncate at `C`, using that
`exp` is `exp C`-Lipschitz on `(-∞, C]`. -/
private lemma exists_boundedContinuousFunction_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [(μ + ν).WeaklyRegular]
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α →ᵇ ℝ, ∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν - ε ≤
      ∫ x, g x ∂μ - ∫ x, (exp (g x) - 1) ∂ν := by
  have hδ : 0 < ε / (1 + exp C) := by positivity
  have hfi : Integrable f (μ + ν) :=
    .of_mem_Icc (-C) C hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hC x))
  obtain ⟨g₀, hg₀, -⟩ := hfi.exists_boundedContinuous_integral_sub_le hδ
  set g : α →ᵇ ℝ := g₀ ⊓ BoundedContinuousFunction.const α C
  have hg : ∀ x, g x = min (g₀ x) C := fun x ↦ by simp [g]
  have hgC : ∀ x, g x ≤ C := fun x ↦ (hg x).trans_le (min_le_right _ _)
  have hdist : ∀ x, |f x - g x| ≤ ‖f x - g₀ x‖ := fun x ↦ by
    simpa [hg, min_eq_left (le_of_abs_le (hC x))] using abs_min_sub_min_le_max (f x) C (g₀ x) C
  have hexp : ∀ x, exp (g x) - exp (f x) ≤ exp C * ‖f x - g₀ x‖ := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (f x - g x)) (exp_pos (g x)).le
    rw [exp_sub, mul_div_cancel₀ _ (exp_pos _).ne'] at h1
    have h2 : exp (g x) ≤ exp C := exp_le_exp.2 (hgC x)
    have h3 := (le_abs_self (g x - f x)).trans ((abs_sub_comm _ _).trans_le (hdist x))
    nlinarith [exp_pos (g x), norm_nonneg (f x - g₀ x)]
  -- Integrability of everything in sight: `f` and `g` are bounded, and `exp f, exp g ≤ exp C`.
  have hfμ := (integrable_add_measure.1 hfi).1
  have hgμ := g.integrable μ
  have hefν : Integrable (fun x ↦ exp (f x)) ν := .of_mem_Icc 0 (exp C) hf.exp.aemeasurable
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (le_of_abs_le (hC x))⟩)
  have hegν : Integrable (fun x ↦ exp (g x)) ν := .of_mem_Icc 0 (exp C)
    g.continuous.measurable.exp.aemeasurable
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (hgC x)⟩)
  have hD : Integrable (fun x ↦ ‖f x - g₀ x‖) (μ + ν) := (hfi.sub (g₀.integrable _)).norm
  obtain ⟨hDμ, hDν⟩ := integrable_add_measure.1 hD
  rw [integral_add_measure hDμ hDν] at hg₀
  have hA : ∫ x, f x ∂μ - ∫ x, g x ∂μ ≤ ∫ x, ‖f x - g₀ x‖ ∂μ := by
    rw [← integral_sub hfμ hgμ]
    exact integral_mono (hfμ.sub hgμ) hDμ fun x ↦ (le_abs_self _).trans (hdist x)
  have hB : ∫ x, (exp (g x) - 1) ∂ν - ∫ x, (exp (f x) - 1) ∂ν ≤
      exp C * ∫ x, ‖f x - g₀ x‖ ∂ν := by
    have hg1 : Integrable (fun x ↦ exp (g x) - 1) ν := hegν.sub (integrable_const 1)
    have hf1 : Integrable (fun x ↦ exp (f x) - 1) ν := hefν.sub (integrable_const 1)
    rw [← integral_sub hg1 hf1, ← integral_const_mul]
    exact integral_mono (hg1.sub hf1) (hDν.const_mul _) fun x ↦ by
      dsimp only
      linarith [hexp x]
  have hDμ0 : 0 ≤ ∫ x, ‖f x - g₀ x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hDν0 : 0 ≤ ∫ x, ‖f x - g₀ x‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
  -- `hg₀` without its denominator: `(1 + exp C) * (∫ ‖f - g₀‖ ∂μ + ∫ ‖f - g₀‖ ∂ν) ≤ ε`.
  have h1 := (le_div_iff₀' (by positivity)).1 hg₀
  have h2 := mul_nonneg (exp_pos C).le hDμ0
  exact ⟨g, by linarith⟩

/-- The **variational formula** for the relative entropy of finite measures on a normal Borel
space, when `μ + ν` is weakly regular: `klDiv μ ν` is the supremum of
`∫ f dμ - ∫ (exp f - 1) dν` over bounded continuous functions `f`. -/
theorem klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular] :
    klDiv μ ν = ⨆ f : α →ᵇ ℝ, ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν) := by
  -- A bounded continuous `f` is integrable, and `exp f` has values in `(0, exp ‖f‖]`.
  refine le_antisymm ?_ (iSup_le fun f ↦ ofReal_integral_sub_integral_exp_sub_one_le_klDiv
    (f.integrable μ) (.of_mem_Icc 0 (exp ‖f‖) f.continuous.measurable.exp.aemeasurable
      (ae_of_all _ fun x ↦ ⟨(exp_pos _).le,
        exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))⟩)))
  obtain ⟨g, hgm, hgC, hle⟩ := exists_seq_klDiv_le_iSup (μ := μ) (ν := ν)
  refine hle.trans (iSup_le fun n ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  obtain ⟨C, hC⟩ := hgC n
  obtain ⟨h, hh⟩ := exists_boundedContinuousFunction_le (μ := μ) (ν := ν) (hgm n) hC
    (NNReal.coe_pos.2 hε)
  calc ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν)
      ≤ ENNReal.ofReal ((∫ x, h x ∂μ - ∫ x, (exp (h x) - 1) ∂ν) + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (∫ x, h x ∂μ - ∫ x, (exp (h x) - 1) ∂ν) + ε := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun f : α →ᵇ ℝ ↦
          ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν)) h

end Normal

variable [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]

/-- **Lower semicontinuity of relative entropy**: `(μ, ν) ↦ klDiv μ ν` is jointly lower
semicontinuous for the weak topology on pairs of finite measures. -/
theorem lowerSemicontinuous_klDiv_finiteMeasure :
    LowerSemicontinuous fun p : FiniteMeasure α × FiniteMeasure α ↦
      klDiv (p.1 : Measure α) (p.2 : Measure α) := by
  simp_rw [klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one]
  refine lowerSemicontinuous_iSup fun f ↦ Continuous.lowerSemicontinuous ?_
  -- `x ↦ exp (f x) - 1` is again bounded and continuous.
  obtain ⟨e, he⟩ : ∃ e : α →ᵇ ℝ, ∀ x, e x = exp (f x) - 1 :=
    ⟨.ofNormedAddCommGroup (fun x ↦ exp (f x) - 1) (by fun_prop) (exp ‖f‖) fun x ↦ by
      have := exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [exp_pos (f x), one_le_exp (norm_nonneg f)], fun _ ↦ rfl⟩
  simp_rw [← he]
  exact ENNReal.continuous_ofReal.comp
    (((FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_fst).sub
      ((FiniteMeasure.continuous_integral_boundedContinuousFunction e).comp continuous_snd))

/-- **Lower semicontinuity of relative entropy**: `(μ, ν) ↦ klDiv μ ν` is jointly lower
semicontinuous for the weak topology on pairs of probability measures. -/
theorem lowerSemicontinuous_klDiv_probabilityMeasure :
    LowerSemicontinuous fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      klDiv (p.1 : Measure α) (p.2 : Measure α) :=
  lowerSemicontinuous_klDiv_finiteMeasure.comp
    (ProbabilityMeasure.toFiniteMeasure_continuous.prodMap
      ProbabilityMeasure.toFiniteMeasure_continuous)

end Topological


end ColdStartV13.TauCetiPort
