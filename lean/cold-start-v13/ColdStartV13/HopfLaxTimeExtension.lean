import ColdStartV13.HopfLaxGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A globally time-Lipschitz extension of t Q_t
The affine envelope is defined at all real times. Its exact derivative at
zero is the input potential, for every bounded continuous input.
-/
namespace ColdStartV13.HopfLaxTimeExtension
open Set Filter Topology
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open scoped BoundedContinuousFunction NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

def timeEnvelope (f : E →ᵇ ℝ) (t : ℝ) (x : E) : ℝ :=
  ⨅ y : E, t*f y + halfQuadraticCost x y

private theorem envelope_bddBelow (f : E →ᵇ ℝ) (t : ℝ) (x : E) :
    BddBelow (range fun y => t*f y + halfQuadraticCost x y) :=
  ⟨-(|t| *‖f‖), fun z ⟨y, hy⟩ => by
    rw [←hy]
    have hN : |f y| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
    have h : -(t*f y) ≤ |t| * ‖f‖ := (neg_le_abs (t*f y)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hN (abs_nonneg t))
    have hc : 0 ≤ halfQuadraticCost x y := by unfold halfQuadraticCost; positivity
    linarith only [h,hc]⟩

theorem timeEnvelope_zero (f : E →ᵇ ℝ) (x : E) : timeEnvelope f 0 x = 0 := by
  rw [timeEnvelope]
  refine le_antisymm ?_ (le_ciInf fun y => ?_)
  · exact (ciInf_le (envelope_bddBelow f 0 x) x).trans (by simp [halfQuadraticCost])
  · simp [halfQuadraticCost]
    positivity

theorem timeEnvelope_eq (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    timeEnvelope f t x = t*hopfLaxAt f t x := by
  refine le_antisymm ?_ ?_
  · rw [mul_comm t, ← div_le_iff₀ ht]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    apply (div_le_iff₀ ht).mpr
    dsimp [timeEnvelope]
    have ha := ciInf_le (envelope_bddBelow f t x) y
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
    simpa only [mul_comm t (f y)] using ha
  · unfold timeEnvelope
    refine le_ciInf fun y => ?_
    have hh := mul_le_mul_of_nonneg_left (hopfLaxAt_le_kernel f ht x y) ht.le
    dsimp [hopfKernel] at hh
    rw [mul_add, mul_div_cancel₀ _ ht.ne'] at hh
    exact hh

theorem timeEnvelope_reflect (f : E →ᵇ ℝ) (t : ℝ) (x : E) :
    timeEnvelope f t x = timeEnvelope (-f) (-t) x := by simp [timeEnvelope]

private theorem envelope_le_diff (f : E →ᵇ ℝ) (t s : ℝ) (x : E) :
    timeEnvelope f t x ≤ timeEnvelope f s x + ‖f‖*|t-s| := by
  rw [timeEnvelope, timeEnvelope]
  apply sub_le_iff_le_add.mp
  refine le_ciInf fun y => sub_le_iff_le_add.mpr ?_
  refine (ciInf_le (envelope_bddBelow f t x) y).trans ?_
  have hnorm : |f y| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
  have h : (t-s)*f y ≤ ‖f‖*|t-s| := (le_abs_self _).trans (by
    rw [abs_mul, mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _))
  linarith only [h, sub_mul t s (f y)]

theorem timeEnvelope_lipschitz (f : E →ᵇ ℝ) (x : E) :
    LipschitzWith ‖f‖₊ (fun t => timeEnvelope f t x) :=
  LipschitzWith.of_dist_le_mul fun t s => by
    rw [Real.dist_eq,Real.dist_eq]
    change |timeEnvelope f t x - timeEnvelope f s x| ≤ ‖f‖ * |t-s|
    have h₁ := envelope_le_diff f t s x
    have h₂ := envelope_le_diff f s t x
    rw [abs_sub_comm] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem timeEnvelope_abs_bound (f : E →ᵇ ℝ) (t : ℝ) (x : E) :
    |timeEnvelope f t x| ≤ ‖f‖ * |t| := by
  have H := (timeEnvelope_lipschitz f x).dist_le_mul t 0
  change dist (timeEnvelope f t x) (timeEnvelope f 0 x) ≤ ‖f‖ * dist t 0 at H
  simpa only [Real.dist_eq,timeEnvelope_zero,sub_zero] using H

theorem timeEnvelope_hasDerivAt_zero [ProperSpace E] (f : E →ᵇ ℝ) (x : E) :
    HasDerivAt (fun t => timeEnvelope f t x) (f x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · have hneg : Tendsto (fun s : ℝ => -s) (𝓝[<] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have H : Tendsto (fun s : ℝ => -s) (𝓝[<] (0:ℝ)) (𝓝 (-(0:ℝ))) :=
          (continuousAt_id.neg (x := (0:ℝ))).continuousWithinAt
        simpa only [neg_zero] using H
      · filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ))] with s hs
        exact neg_pos.mpr (show s < 0 from hs)
    have h := ((hopfLax_tendsto_right_zero (-f) x).comp hneg).neg
    have hg : (fun s => -(hopfLaxAt (-f) (-s) x)) =ᶠ[𝓝[<] (0:ℝ)]
        slope (fun s => timeEnvelope f s x) 0 := by
      filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ))] with s hs
      have hs0 : s < 0 := hs
      rw [slope_def_field,timeEnvelope_zero, sub_zero,sub_zero,timeEnvelope_reflect f s,
        timeEnvelope_eq (-f) (neg_pos.mpr hs0)]
      rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hs0.ne]
    simpa only [BoundedContinuousFunction.neg_apply,neg_neg] using h.congr' hg
  · apply (hopfLax_tendsto_right_zero f x).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
    have hs0 : 0 < s := hs
    rw [slope_def_field,timeEnvelope_zero,sub_zero,sub_zero,timeEnvelope_eq f hs0]
    rw [mul_div_cancel_left₀ _ hs0.ne']

end
end ColdStartV13.HopfLaxTimeExtension
