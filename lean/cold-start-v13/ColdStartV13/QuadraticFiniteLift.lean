/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license; see docs/reuse/tauceti/LICENSE.

The finite conditional gluing proof adapts the private lemma
isCoupling_glue in TauCeti v4.37.0, commit
8da081f38942c3b2b4930ac863f772106d6ef9d8,
TauCeti/MeasureTheory/OptimalTransport/Duality/Compact.lean.
The interface uses explicit matrix entries/row/column sums, and proves
the full matrix pushforward identity separately.
-/
import ColdStartV13.QuadraticDualityBridge
import Mathlib.Probability.ConditionalProbability

/-! # Exact finite matrix lifts for bounded-cost approximation -/

namespace ColdStartV13.QuadraticFiniteLift

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace ι] [DiscreteMeasurableSpace κ]

/-- The explicit product of the conditional marginals in each matrix cell,
weighted by the nonnegative matrix entries. -/
def finiteGlue (p : Measure E) (q : Measure F) (a : E → ι) (b : F → κ)
    (w : ι → κ → ℝ≥0∞) : Measure (E × F) :=
  ∑ i, ∑ j, w i j • (p[|a ⁻¹' {i}]).prod (q[|b ⁻¹' {j}])

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace ι] [DiscreteMeasurableSpace κ] in
private theorem row_fiber_ne_zero {p : Measure E} {a : E → ι} {w : ι → κ → ℝ≥0∞}
    (hwrow : ∀ i, ∑ j, w i j = p (a ⁻¹' {i})) {i : ι} {j : κ} (h : w i j ≠ 0) :
    p (a ⁻¹' {i}) ≠ 0 := by
  intro h0
  apply h
  have hw := Finset.single_le_sum (f:=w i) (fun _ _ => zero_le) (Finset.mem_univ j)
  exact le_antisymm (hw.trans_eq ((hwrow i).trans h0)) zero_le

omit [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace ι] [DiscreteMeasurableSpace κ] in
private theorem col_fiber_ne_zero {q : Measure F} {b : F → κ} {w : ι → κ → ℝ≥0∞}
    (hwcol : ∀ j, ∑ i, w i j = q (b ⁻¹' {j})) {i : ι} {j : κ} (h : w i j ≠ 0) :
    q (b ⁻¹' {j}) ≠ 0 := by
  intro h0
  apply h
  have hw := Finset.single_le_sum (f:=fun i => w i j) (fun _ _ => zero_le)
    (Finset.mem_univ i)
  exact le_antisymm (hw.trans_eq ((hwcol j).trans h0)) zero_le

/-- The lift from a finite transport matrix has exactly the original
marginals. Null cells are handled by their forced zero entries. -/
theorem finiteGlue_marginals (p : Measure E) (q : Measure F)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (a : E → ι) (b : F → κ) (ha : Measurable a) (hb : Measurable b)
    (w : ι → κ → ℝ≥0∞)
    (hwrow : ∀ i, ∑ j, w i j = p (a ⁻¹' {i}))
    (hwcol : ∀ j, ∑ i, w i j = q (b ⁻¹' {j})) :
    (finiteGlue p q a b w).fst = p ∧ (finiteGlue p q a b w).snd = q := by
  have hmapfst : ∀ i j, Measure.map Prod.fst
      (w i j • (p[|a ⁻¹' {i}]).prod (q[|b ⁻¹' {j}])) = w i j • p[|a ⁻¹' {i}] := by
    intro i j
    rcases eq_or_ne (w i j) 0 with h | h
    · simp [h]
    · have := ProbabilityTheory.cond_isProbabilityMeasure (col_fiber_ne_zero hwcol h)
      rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
        measure_univ, one_smul]
  have hmapsnd : ∀ i j, Measure.map Prod.snd
      (w i j • (p[|a ⁻¹' {i}]).prod (q[|b ⁻¹' {j}])) = w i j • q[|b ⁻¹' {j}] := by
    intro i j
    rcases eq_or_ne (w i j) 0 with h | h
    · simp [h]
    · have := ProbabilityTheory.cond_isProbabilityMeasure (row_fiber_ne_zero hwrow h)
      rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
        measure_univ, one_smul]
  constructor
  · rw [Measure.fst, finiteGlue]
    have hstep : Measure.map Prod.fst
        (∑ i, ∑ j, w i j • (p[|a ⁻¹' {i}]).prod (q[|b ⁻¹' {j}])) =
        ∑ i, p (a ⁻¹' {i}) • p[|a ⁻¹' {i}] := by
      rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.map_finset_sum' measurable_fst.aemeasurable,
        Finset.sum_congr rfl fun j _ ↦ hmapfst i j, ← Finset.sum_smul, hwrow i]
    rw [hstep]
    exact ProbabilityTheory.sum_meas_smul_cond_fiber ha p
  · rw [Measure.snd, finiteGlue]
    have hstep : Measure.map Prod.snd
        (∑ i, ∑ j, w i j • (p[|a ⁻¹' {i}]).prod (q[|b ⁻¹' {j}])) =
        ∑ j, q (b ⁻¹' {j}) • q[|b ⁻¹' {j}] := by
      rw [Measure.map_finset_sum' measurable_snd.aemeasurable]
      rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        (Measure.map_finset_sum' (m:=fun j ↦ w i j • (p[|a ⁻¹' {i}]).prod
          (q[|b ⁻¹' {j}])) measurable_snd.aemeasurable).trans
            (Finset.sum_congr rfl fun j _ ↦ hmapsnd i j), Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, hwcol j]
    rw [hstep]
    exact ProbabilityTheory.sum_meas_smul_cond_fiber hb q

omit [Fintype ι] in
private theorem map_cond_fiber (p : Measure E) [IsProbabilityMeasure p]
    (a : E → ι) (ha : Measurable a) (i : ι) (hp0 : p (a ⁻¹' {i}) ≠ 0) :
    (p[|a ⁻¹' {i}]).map a = Measure.dirac i := by
  have : IsProbabilityMeasure p[|a ⁻¹' {i}] := ProbabilityTheory.cond_isProbabilityMeasure hp0
  have h : a =ᵐ[p[|a ⁻¹' {i}]] (fun _ => i) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (μ:=p) (ha (.singleton i))] with x hx
    exact hx
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

/-- The pushed lift recovers the entire finite transport matrix, not just its
row and column marginals. This allows the discrete cost to be evaluated
exactly on the lifted plan. -/
theorem finiteGlue_map_codes (p : Measure E) (q : Measure F)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (a : E → ι) (b : F → κ) (ha : Measurable a) (hb : Measurable b)
    (w : ι → κ → ℝ≥0∞)
    (hwrow : ∀ i, ∑ j, w i j = p (a ⁻¹' {i}))
    (hwcol : ∀ j, ∑ i, w i j = q (b ⁻¹' {j})) :
    (finiteGlue p q a b w).map (Prod.map a b) =
      ∑ i, ∑ j, w i j • Measure.dirac (i,j) := by
  have hm (m : Measure (E × F)) : AEMeasurable (Prod.map a b) m := (ha.prodMap hb).aemeasurable
  rw [finiteGlue, Measure.map_finset_sum' (hm _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_finset_sum' (hm _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (w i j) 0 with h | h
  · simp [h]
  · rw [Measure.map_smul _ (hm _), ← Measure.map_prod_map _ _ ha hb,
      map_cond_fiber p a ha i (row_fiber_ne_zero hwrow h),
      map_cond_fiber q b hb j (col_fiber_ne_zero hwcol h), Measure.dirac_prod_dirac]

/-- Evaluate a code-measurable cost exactly after the lift. -/
theorem finiteGlue_lintegral_codes (p : Measure E) (q : Measure F)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (a : E → ι) (b : F → κ) (ha : Measurable a) (hb : Measurable b)
    (w : ι → κ → ℝ≥0∞)
    (hwrow : ∀ i, ∑ j, w i j = p (a ⁻¹' {i}))
    (hwcol : ∀ j, ∑ i, w i j = q (b ⁻¹' {j}))
    (c : ι × κ → ℝ≥0∞) (hc : Measurable c) :
    (∫⁻ z : E × F, c (a z.1,b z.2) ∂(finiteGlue p q a b w)) =
      ∑ i, ∑ j, w i j * c (i,j) := by
  have h := lintegral_map (μ:=finiteGlue p q a b w) hc (ha.prodMap hb)
  rw [finiteGlue_map_codes p q a b ha hb w hwrow hwcol] at h
  change (∫⁻ z : E × F, c (Prod.map a b z) ∂(finiteGlue p q a b w)) = _
  simpa only [lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac' _ hc] using h.symm

open ColdStartV13.QuadraticDualityBridge in
/-- Concrete finite-support primal approximation, with separately averaged
per-marginal errors rather than a restrictive pointwise uniform error.
The coupling is constructed and all the finite weights are used exactly. -/
theorem couplingCost_le_matrix_add_errors
    [NormedAddCommGroup E] (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (a : E → ι) (b : E → κ) (ha : Measurable a) (hb : Measurable b)
    (w : ι → κ → ℝ≥0∞)
    (hwrow : ∀ i, ∑ j, w i j = p (a ⁻¹' {i}))
    (hwcol : ∀ j, ∑ i, w i j = q (b ⁻¹' {j}))
    (c : E × E → ℝ) (C : ι × κ → ℝ≥0∞) (hC : Measurable C)
    (e d : E → ℝ≥0∞) (he : Measurable e) (hd : Measurable d)
    (herr : ∀ z, ENNReal.ofReal (c z) ≤ C (a z.1,b z.2) + (e z.1 + d z.2)) :
    couplingCost c p q ≤ (∑ i, ∑ j, w i j * C (i,j)) + ((∫⁻ x, e x ∂p) + ∫⁻ y, d y ∂q) := by
  let π := finiteGlue p q a b w
  have hπ : π.fst = p ∧ π.snd = q := finiteGlue_marginals p q a b ha hb w hwrow hwcol
  have hpe : (∫⁻ z : E × E, e z.1 ∂π) = ∫⁻ x, e x ∂p := by
    exact (lintegral_map (μ:=π) he measurable_fst).symm.trans (by rw [← Measure.fst, hπ.1])
  have hqd : (∫⁻ z : E × E, d z.2 ∂π) = ∫⁻ y, d y ∂q := by
    exact (lintegral_map (μ:=π) hd measurable_snd).symm.trans (by rw [← Measure.snd, hπ.2])
  have hcode : Measurable (fun z : E × E => C (a z.1,b z.2)) := hC.comp (ha.prodMap hb)
  refine (iInf_le (fun σ : Couplings p q => ∫⁻ z, ENNReal.ofReal (c z) ∂σ.1) ⟨π,hπ⟩).trans ?_
  change (∫⁻ z, ENNReal.ofReal (c z) ∂π) ≤ _
  calc (∫⁻ z, ENNReal.ofReal (c z) ∂π) ≤
      ∫⁻ z, (C (a z.1,b z.2) + (e z.1 + d z.2)) ∂π := lintegral_mono herr
    _ = (∑ i, ∑ j, w i j * C (i,j)) + ((∫⁻ x, e x ∂p) + ∫⁻ y, d y ∂q) := by
      rw [lintegral_add_left hcode, lintegral_add_left (f:=fun z : E × E => e z.1)
        (he.comp measurable_fst), hpe, hqd, finiteGlue_lintegral_codes p q a b ha hb w hwrow hwcol C hC]

end
end ColdStartV13.QuadraticFiniteLift
