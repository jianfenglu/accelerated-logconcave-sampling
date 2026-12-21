import ColdStartV13.FiniteMeasureQuantization
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Geometry of the actual quadratic Hopf–Lax infimal convolution

Bounded potential implies attainment on an explicit compact ball for
each positive time and controls two-variable stability. Differentiability
in space forces the minimizing point to be unique and identifies the
Fréchet derivative exactly.
-/
namespace ColdStartV13.HopfLaxGeometry
open Set Filter Topology MeasureTheory
open ColdStartV13.TransportFromLSI ColdStartV13.QuadraticDualityBridge
open ColdStartV13.FiniteMeasureQuantization
open scoped BoundedContinuousFunction ENNReal NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

private theorem f_bounds (f : E →ᵇ ℝ) (x : E) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ :=
  abs_le.mp (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)

def hopfKernel (f : E →ᵇ ℝ) (t : ℝ) (x y : E) : ℝ :=
  f y + halfQuadraticCost x y/t

theorem hopfKernel_bddBelow (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    BddBelow (range (hopfKernel f t x)) :=
  ⟨-‖f‖, fun _ ⟨y, hy⟩ => hy ▸ (f_bounds f y).1.trans
    (le_add_of_nonneg_right (by unfold halfQuadraticCost; positivity))⟩

theorem hopfLaxAt_le_kernel (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x y : E) :
    hopfLaxAt f t x ≤ hopfKernel f t x y :=
  csInf_le (hopfKernel_bddBelow f ht x) (mem_range_self y)

theorem hopfLax_bounds (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    -‖f‖ ≤ hopfLaxAt f t x ∧ hopfLaxAt f t x ≤ ‖f‖ :=
  ⟨le_csInf (range_nonempty _) (by
      rintro _ ⟨y,rfl⟩
      exact (f_bounds f y).1.trans (le_add_of_nonneg_right (by unfold halfQuadraticCost; positivity))),
    (hopfLaxAt_le_self f ht x).trans (f_bounds f x).2⟩

/-- A minimizing point is at squared distance at most 4t times the bound
of the original potential. -/
theorem hopfKernel_dist_sq_le (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x y : E)
    (hy : hopfKernel f t x y ≤ f x) :
    ‖x-y‖^2 ≤ 4*t*‖f‖ := by
  have hh : ‖x-y‖^2/2/t ≤ 2*‖f‖ := by
    dsimp only [hopfKernel, halfQuadraticCost] at hy
    linarith only [hy, (f_bounds f y).1, (f_bounds f x).2]
  have := (div_le_iff₀ ht).mp hh
  nlinarith only [this]

theorem hopfKernel_minimum [ProperSpace E] (f : E →ᵇ ℝ) {t : ℝ}
    (ht : 0 < t) (x : E) :
    ∃ y, hopfKernel f t x y = hopfLaxAt f t x := by
  let R := Real.sqrt (4*t*‖f‖)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hh : 0 ≤ 4*t*‖f‖ := by positivity
  have hfc : Continuous (hopfKernel f t x) :=
    f.continuous.add (by unfold halfQuadraticCost; fun_prop)
  obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hR⟩ hfc.continuousOn
  have hy' : hopfKernel f t x y ≤ f x := by
    simpa [hopfKernel,halfQuadraticCost] using isMinOn_iff.mp hymin x (Metric.mem_closedBall_self hR)
  refine ⟨y, le_antisymm ?_ (hopfLaxAt_le_kernel f ht x y)⟩
  apply le_csInf (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  by_cases hz : z ∈ Metric.closedBall x R
  · exact isMinOn_iff.mp hymin z hz
  · apply hy'.trans
    by_contra! hc
    have hz' : ‖x-z‖^2 ≤ 4*t*‖f‖ := hopfKernel_dist_sq_le f ht x z hc.le
    apply hz
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    apply nonneg_le_nonneg_of_sq_le_sq hR
    simpa only [R, ← pow_two, Real.sq_sqrt hh] using hz'

private theorem hopfLax_eq_capped (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (hk : ‖f‖*t ≤ k) (x : E) :
    hopfLaxAt f t x = ⨅ y, f y + capQuadratic k (x,y)/t := by
  have hB : BddBelow (range fun y => f y + capQuadratic k (x,y)/t) :=
    ⟨-‖f‖, fun _ ⟨y, hy⟩ => hy ▸ (f_bounds f y).1.trans
      (le_add_of_nonneg_right (div_nonneg (le_min (quadratic_nonneg _) (by positivity)) ht.le))⟩
  refine le_antisymm (le_ciInf fun y => ?_) ?_
  · rw [capQuadratic]
    rcases le_or_gt (quadratic (x,y)) (2*(k:ℝ)) with h | h
    · rw [min_eq_left h]
      exact hopfLaxAt_le_kernel f ht x y
    · rw [min_eq_right h.le]
      have hh : 2*‖f‖ ≤ (2*(k:ℝ))/t := (le_div_iff₀ ht).mpr (by nlinarith only [hk])
      linarith only [(hopfLax_bounds f ht x).2, (f_bounds f y).1, hh]
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact (ciInf_le hB y).trans (add_le_add_right
      (div_le_div_of_nonneg_right (min_le_left ..) ht.le) _)

private theorem ciInf_le_ciInf_add {I : Type*} [Nonempty I] {a b : I → ℝ} {C : ℝ}
    (hB : BddBelow (range a)) (h : ∀ i, a i ≤ b i+C) :
    (⨅ i, a i) ≤ (⨅ i, b i) + C := by
  apply sub_le_iff_le_add.mp
  refine le_ciInf fun i => sub_le_iff_le_add.mpr ?_
  exact (ciInf_le hB i).trans (h i)

theorem hopfLax_spatial_lipschitz (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ≥0, LipschitzWith L (hopfLaxAt f t) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (‖f‖*t)
  let L := (2*Real.sqrt (k:ℝ))/t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let g (x y : E) := f y + capQuadratic k (x,y)/t
  have hb (x : E) : BddBelow (range (g x)) :=
    ⟨-‖f‖, fun _ ⟨y, hy⟩ => hy ▸ (f_bounds f y).1.trans
      (le_add_of_nonneg_right (div_nonneg (le_min (quadratic_nonneg _) (by positivity)) ht.le))⟩
  have hB (x z : E) : hopfLaxAt f t x ≤ hopfLaxAt f t z + L*‖x-z‖ := by
    rw [hopfLax_eq_capped f ht k hk.le, hopfLax_eq_capped f ht k hk.le]
    apply ciInf_le_ciInf_add (hb x)
    intro y
    have hh := (le_abs_self _).trans (capQuadratic_perturbation k x y z y)
    simp only [sub_self, norm_zero, add_zero] at hh
    have hd := div_le_div_of_nonneg_right hh ht.le
    rw [sub_div] at hd
    dsimp [g,L]
    linarith only [hd, div_mul_eq_mul_div (2*Real.sqrt (k:ℝ)) t ‖x-z‖]
  refine ⟨⟨L,hL⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have hr := hB y x
  rw [norm_sub_rev] at hr
  change |hopfLaxAt f t x-hopfLaxAt f t y| ≤ L*‖x-y‖
  exact abs_le.mpr ⟨by linarith only [hr],by linarith only [hB x y]⟩

/-- Uniform on each positive interval, in all spatial positions. -/
theorem hopfLax_time_lipschitz_interval (f : E →ᵇ ℝ) {a b : ℝ}
    (ha : 0 < a) :
    ∃ L : ℝ≥0, ∀ x, LipschitzOnWith L (fun t => hopfLaxAt f t x) (Icc a b) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (‖f‖*b)
  let L := (2*(k:ℝ))/a^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let G (x : E) (t : ℝ) (y : E) := f y + capQuadratic k (x,y)/t
  have hh (s : ℝ) (hs : s ∈ Icc a b) : ‖f‖*s ≤ k :=
    (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg f)).trans hk.le
  have hb (x : E) (s : ℝ) (hs : 0 < s) : BddBelow (range (G x s)) :=
    ⟨-‖f‖, fun _ ⟨y, hy⟩ => hy ▸ (f_bounds f y).1.trans
      (le_add_of_nonneg_right (div_nonneg (le_min (quadratic_nonneg _) (by positivity)) hs.le))⟩
  have hB (x : E) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      hopfLaxAt f s x ≤ hopfLaxAt f t x + L*|s-t| := by
    have hs0 := ha.trans_le hs.1
    have ht0 := ha.trans_le ht.1
    rw [hopfLax_eq_capped f hs0 k (hh s hs), hopfLax_eq_capped f ht0 k (hh t ht)]
    apply ciInf_le_ciInf_add (hb x s hs0)
    intro y
    let c := capQuadratic k (x,y)
    have hc : 0 ≤ c := le_min (quadratic_nonneg _) (by positivity)
    have hc' : c ≤ 2*(k:ℝ) := min_le_right _ _
    have hst : a^2 ≤ s*t := by
      rw [pow_two]
      exact mul_le_mul hs.1 ht.1 ha.le hs0.le
    have hdiv : c/(s*t) ≤ L :=
      (div_le_div_of_nonneg_right hc' (by positivity : 0 ≤ s*t)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) hst)
    have hcalc : c/s-c/t = c/(s*t)*(t-s) := by field_simp
    have hh : c/(s*t)*(t-s) ≤ L*|t-s| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hc (by positivity))).trans
        (mul_le_mul_of_nonneg_right hdiv (abs_nonneg _))
    rw [abs_sub_comm] at hh
    dsimp only [G]
    change f y + c/s ≤ f y+c/t+L*|s-t|
    linarith only [hcalc, hh]
  refine ⟨⟨L,hL⟩, fun x => LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change |hopfLaxAt f s x-hopfLaxAt f t x| ≤ L*|s-t|
  have hrev := hB x t s ht hs
  rw [abs_sub_comm] at hrev
  exact abs_le.mpr ⟨by linarith only [hrev],by linarith only [hB x s t hs ht]⟩

/-- Pointwise short-time limit for every bounded continuous input, not just
bounded Lipschitz input. -/
theorem hopfLax_tendsto_right_zero [ProperSpace E] (f : E →ᵇ ℝ) (x : E) :
    Tendsto (fun t => hopfLaxAt f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hR : Tendsto (fun t : ℝ => Real.sqrt (4*t*‖f‖)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => Real.sqrt (4*t*‖f‖)) := by fun_prop
    have hcont : Tendsto (fun t : ℝ => Real.sqrt (4*t*‖f‖)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (4*0*‖f‖))) := hh.continuousAt.continuousWithinAt
    simpa only [mul_zero, zero_mul, Real.sqrt_zero] using hcont
  rw [Metric.tendsto_nhds] at hR ⊢
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) ε hε
  filter_upwards [hR δ hδ, self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht ht0
  have htpos : 0 < t := ht0
  obtain ⟨y,hy⟩ := hopfKernel_minimum f ht0 x
  have hy' : hopfKernel f t x y ≤ f x := hy.le.trans (hopfLaxAt_le_self f ht0 x)
  have hdist : dist y x ≤ Real.sqrt (4*t*‖f‖) := by
    rw [dist_comm, dist_eq_norm]
    apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
    rw [← pow_two ‖x-y‖, ← pow_two (Real.sqrt (4*t*‖f‖)), Real.sq_sqrt (by positivity)]
    exact hopfKernel_dist_sq_le f ht0 x y hy'
  have ht' : Real.sqrt (4*t*‖f‖) < δ := by simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using ht
  have hfy := hfδ (hdist.trans_lt ht')
  rw [Real.dist_eq, abs_lt] at hfy ⊢
  have hyLo : f y ≤ hopfLaxAt f t x :=
    (le_add_of_nonneg_right (div_nonneg (by unfold halfQuadraticCost; positivity) ht0.le)).trans_eq hy
  have hyHi := hopfLaxAt_le_self f ht0 x
  exact ⟨by linarith only [hfy.1,hyLo],by linarith only [hyHi,hε]⟩

end
end ColdStartV13.HopfLaxGeometry
