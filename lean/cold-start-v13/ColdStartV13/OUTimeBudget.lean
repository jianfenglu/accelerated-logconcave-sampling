import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite-difference integration and Fatou step of the marked OU bound. -/
namespace ColdStartV13.OUTimeBudget

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

private theorem local_integrable_energy {e : ℝ → ℝ} {M : ℝ}
    (he : Measurable e) (hE : ∀ t ∈ Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable e volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun' he.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have hT : 0 ≤ t := (le_min ha hb).trans ht.1.le
  change ‖e t‖ ≤ M
  rw [Real.norm_of_nonneg (hE t hT).1]
  exact (hE t hT).2

/-- Exact scalar integrated difference budget on any finite positive window.
This is the calculus step after substituting the L² Markov increment identity. -/
theorem finite_window_budget {e : ℝ → ℝ} {M a b s : ℝ}
    (he : Measurable e) (hE : ∀ t ∈ Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ M)
    (hmono : AntitoneOn e (Ici 0)) (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 < s) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal ((e t-e (t+s))/s)) ≤ ENNReal.ofReal M := by
  have hb := ha.trans hab
  have hI := local_integrable_energy he hE ha hb
  have hJ := local_integrable_energy he hE (by positivity : 0 ≤ a+s) (by positivity : 0 ≤ b+s)
  have hJs : IntervalIntegrable (fun t => e (t+s)) volume a b :=
    by simpa only [add_sub_cancel_right] using hJ.comp_add_right s (by simp)
  have hI' : Integrable (fun t => (e t-e (t+s))/s) (volume.restrict (Ioc a b)) := by
    simpa only [div_eq_mul_inv] using ((hI.sub hJs).1).mul_const s⁻¹
  have hF (x : ℝ) (hx : x ∈ Ioc a b) : 0 ≤ (e x-e (x+s))/s := by
    have hx0 : 0 ≤ x := ha.trans hx.1.le
    exact div_nonneg (sub_nonneg.mpr (hmono hx0 (show x+s ∈ Ici 0 from add_nonneg hx0 hs.le) (by linarith))) hs.le
  have hNN : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ (e t-e (t+s))/s :=
    (ae_restrict_mem measurableSet_Ioc).mono hF
  rw [← ofReal_integral_eq_lintegral_ofReal hI' hNN]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_div,
    intervalIntegral.integral_sub hI hJs,intervalIntegral.integral_comp_add_right]
  have hdiff := intervalIntegral.integral_interval_sub_interval_comm' hI hJ
    (local_integrable_energy he hE ha (by positivity : 0 ≤ a+s))
  rw [hdiff,intervalIntegral.integral_symm b (b+s),intervalIntegral.integral_symm a (a+s)]
  have hL : (∫ t in a..a+s, e t) ≤ s*M := by
    have h' := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hs.le)
      (local_integrable_energy he hE ha (by positivity : 0 ≤ a+s))
      (intervalIntegrable_const (c := M))
      (fun t ht => (hE t (ha.trans ht.1)).2)
    rwa [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at h'
  have hR : 0 ≤ (∫ t in b..b+s, e t) :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hs.le)
      (fun t ht => (hE t (hb.trans ht.1)).1)
  exact (div_le_iff₀ hs).2 (by linarith [mul_comm M s])

/-- Fatou transfers the uniform integrated step budget to any genuine
pointwise inferior limit, over the whole positive time axis. No smoothness
or continuity of the bounded energy function is assumed. -/
theorem budget_of_liminf {e : ℝ → ℝ} {M : ℝ} (he : Measurable e)
    (hE : ∀ t ∈ Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ M)
    (hmono : AntitoneOn e (Ici 0)) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (J : ℝ → ℝ≥0∞)
    (hJ : ∀ t ∈ Ioi (0:ℝ),
      J t ≤ liminf (fun n => ENNReal.ofReal ((e t-e (t+s n))/s n)) atTop) :
    (∫⁻ t in Ioi (0:ℝ), J t) ≤ ENNReal.ofReal M := by
  let K := fun n : ℕ => Ioc (0:ℝ) (n:ℝ)
  have hK : (⋃ n, K n) = Ioi (0:ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact hn.1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨n,ht,hn.le⟩
  have hKD : Directed (· ⊆ ·) K := by
    refine Monotone.directed_le ?_
    intro a b hab
    exact Ioc_subset_Ioc_right (by exact_mod_cast hab)
  rw [← hK,setLIntegral_iUnion_of_directed J hKD]
  refine iSup_le (fun k => ?_)
  let μ : Measure ℝ := volume.restrict (K k)
  let F := fun n t => ENNReal.ofReal ((e t-e (t+s n))/s n)
  have hF (n : ℕ) : Measurable (F n) :=
    ((he.sub (he.comp (measurable_id.add_const _))).div_const _).ennreal_ofReal
  have h₁ : (∫⁻ t, J t ∂μ) ≤ ∫⁻ t, liminf (fun n => F n t) atTop ∂μ :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hJ t ht.1)
  refine h₁.trans ((lintegral_liminf_le hF).trans ?_)
  have hInt (n : ℕ) : (∫⁻ t, F n t ∂μ) ≤ ENNReal.ofReal M :=
    finite_window_budget he hE hmono le_rfl (Nat.cast_nonneg k) (hs n)
  have hh : liminf (fun _ : ℕ => ENNReal.ofReal M) atTop = ENNReal.ofReal M :=
    tendsto_const_nhds.liminf_eq
  rw [← hh]
  exact liminf_le_liminf (Eventually.of_forall hInt)

end
end ColdStartV13.OUTimeBudget
