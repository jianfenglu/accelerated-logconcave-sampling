import ColdStartV13.QuadraticFiniteLift
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Arbitrarily accurate measurable finite quantizers
For a probability law with a first moment, the checked simple-function
density in L¹ gives actual finite quantizer codes with vanishing average
spatial error. This avoids additional covering and tail assumptions.
-/

namespace ColdStartV13.FiniteMeasureQuantization

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem exists_measurable_finite_L1_quantizer (p : Measure E)
    (hp : MemLp (fun x : E => x) 1 p) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (a : E → Fin n) (v : Fin n → E), Measurable a ∧
      (∫⁻ x, ‖x - v (a x)‖ₑ ∂p) < ε := by
  obtain ⟨s, hs, hm⟩ := hp.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε
  let T := {x // x ∈ s.range}
  have : Fintype T := Finset.fintypeCoeSort s.range
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let a : E → Fin n := fun x => e ⟨s x, s.mem_range_self x⟩
  let v : Fin n → E := fun i => (e.symm i).1
  have hrec (x : E) : v (a x) = s x := by simp [v, a]
  have ha : Measurable a := by
    apply measurable_to_countable'
    intro i
    have he : a ⁻¹' {i} = s ⁻¹' {v i} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        rw [← h, hrec]
      · intro h
        have he' : (⟨s x, s.mem_range_self x⟩ : T) = e.symm i := Subtype.ext h
        exact (congrArg e he').trans (e.apply_symm_apply i)
    rw [he]
    exact s.measurable (measurableSet_singleton _)
  rw [eLpNorm_one_eq_lintegral_enorm (hp.aestronglyMeasurable.sub hm.aestronglyMeasurable)] at hs
  exact ⟨n, a, v, ha, by simpa only [hrec, Pi.sub_apply] using hs⟩

open ColdStartV13.QuadraticDualityBridge in
omit [MeasurableSpace E] [BorelSpace E] in
/-- Global two-variable modulus for the capped quadratic, including outside
any compact region. Thus the L¹ quantizer controls the lifted primal error. -/
theorem capQuadratic_perturbation (n : ℕ) (x y x' y' : E) :
    |capQuadratic n (x,y) - capQuadratic n (x',y')| ≤
      (2*Real.sqrt (n:ℝ)) * (‖x-x'‖ + ‖y-y'‖) := by
  let r := 2*Real.sqrt (n:ℝ)
  let a := ‖x-y‖
  let b := ‖x'-y'‖
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r^2/2 = 2*(n:ℝ) := by
    unfold r
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hc (z : ℝ) (hz : 0 ≤ z) :
      min (z^2/2) (2*(n:ℝ)) = (min z r)^2/2 := by
    rcases le_or_gt z r with h | h
    · rw [min_eq_left h, min_eq_left]
      rw [← hr2]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz h 2) (by norm_num)
    · rw [min_eq_right h.le, min_eq_right, hr2]
      rw [← hr2]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr h.le 2) (by norm_num)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  change |min (a^2/2) (2*(n:ℝ)) - min (b^2/2) (2*(n:ℝ))| ≤
    r*(‖x-x'‖ + ‖y-y'‖)
  rw [hc a ha, hc b hb]
  have he : (min a r)^2/2 - (min b r)^2/2 =
      (min a r-min b r)*((min a r+min b r)/2) := by ring
  have hu : 0 ≤ (min a r+min b r)/2 :=
    div_nonneg (add_nonneg (le_min ha hr) (le_min hb hr)) (by norm_num)
  have hu' : (min a r+min b r)/2 ≤ r := by
    linarith only [min_le_right a r, min_le_right b r]
  have hd : |min a r - min b r| ≤ |a-b| := by
    simpa using abs_min_sub_min_le_max a r b r
  have he' : |a-b| ≤ ‖x-x'‖ + ‖y-y'‖ := by
    unfold a b
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (x-y)-(x'-y') = (x-x')-(y-y') by abel]
    exact norm_sub_le _ _
  rw [he, abs_mul, abs_of_nonneg hu]
  exact mul_le_mul (hd.trans he') hu' hu (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>
    (fun h => h.trans_eq (mul_comm ..))

open ColdStartV13.QuadraticDualityBridge ColdStartV13.QuadraticFiniteLift in
/-- Any transport matrix of the rounded laws gives a valid upper bound on
the actual capped primal, with the sharp displayed reconstruction term
against the two original laws. The quantizers above make this term
arbitrarily small on first-moment laws. -/
theorem capCost_le_codeMatrix_add_L1_errors [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (k : ℕ)
    {n m : ℕ} (a : E → Fin n) (b : E → Fin m) (ha : Measurable a) (hb : Measurable b)
    (u : Fin n → E) (v : Fin m → E) (w : Fin n → Fin m → ℝ≥0∞)
    (hwrow : ∀ i, ∑ j, w i j = p (a ⁻¹' {i}))
    (hwcol : ∀ j, ∑ i, w i j = q (b ⁻¹' {j})) :
    couplingCost (capQuadratic k) p q ≤
      (∑ i, ∑ j, w i j * ENNReal.ofReal (capQuadratic k (u i,v j))) +
        ENNReal.ofReal (2*Real.sqrt (k:ℝ)) *
          ((∫⁻ x, ‖x-u (a x)‖ₑ ∂p) + ∫⁻ y, ‖y-v (b y)‖ₑ ∂q) := by
  let L := 2*Real.sqrt (k:ℝ)
  let C := fun ij : Fin n × Fin m => ENNReal.ofReal (capQuadratic k (u ij.1,v ij.2))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have he : Measurable (fun x => ‖x-u (a x)‖ₑ) :=
    (measurable_id.sub ((measurable_of_countable u).comp ha)).enorm
  have hd : Measurable (fun y => ‖y-v (b y)‖ₑ) :=
    (measurable_id.sub ((measurable_of_countable v).comp hb)).enorm
  have hbound := couplingCost_le_matrix_add_errors p q a b ha hb w hwrow hwcol
    (capQuadratic k) C (measurable_of_countable C)
    (fun x => ENNReal.ofReal L * ‖x-u (a x)‖ₑ)
    (fun y => ENNReal.ofReal L * ‖y-v (b y)‖ₑ)
    (measurable_const.mul he) (measurable_const.mul hd) (fun z => ?_)
  · rw [lintegral_const_mul _ he, lintegral_const_mul _ hd, ← mul_add] at hbound
    exact hbound
  · have hb := (le_abs_self _).trans (capQuadratic_perturbation k z.1 z.2 (u (a z.1)) (v (b z.2)))
    have hb' : capQuadratic k z ≤ capQuadratic k (u (a z.1), v (b z.2)) +
        (L*‖z.1-u (a z.1)‖ + L*‖z.2-v (b z.2)‖) := by
      change capQuadratic k z - capQuadratic k (u (a z.1), v (b z.2)) ≤
        L*(‖z.1-u (a z.1)‖+‖z.2-v (b z.2)‖) at hb
      linarith only [hb, mul_add L ‖z.1-u (a z.1)‖ ‖z.2-v (b z.2)‖]
    dsimp only [C]
    have hC0 : 0 ≤ capQuadratic k (u (a z.1), v (b z.2)) := le_min (quadratic_nonneg _) (by positivity)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul hL,
      ← ENNReal.ofReal_add (mul_nonneg hL (norm_nonneg _)) (mul_nonneg hL (norm_nonneg _)),
      ← ENNReal.ofReal_add hC0 (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb'

end
end ColdStartV13.FiniteMeasureQuantization
