import ColdStartV13.GainFirstBounds

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open ColdStartV13.GainFirstBounds ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature

namespace ColdStartV13.GainHeatCenterMultiplier

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem v13_gain_center_multiplier_norm {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t)
    (t : ℝ) (ht : t ∈ Icc 0 s) (x w : E) :
    ‖ContinuousLinearMap.id ℝ E + (r*t) • fderiv ℝ (fun y => A t y w) x‖ ≤ 1+a*(r*t)^2 := by
  let J := fderiv ℝ (fun y => A t y w) x
  have hJ : ‖J‖ ≤ r*a*t :=
    v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA t ht x w
  have hc := mul_nonneg hr.le ht.1
  change ‖ContinuousLinearMap.id ℝ E + (r*t) • J‖ ≤ _
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖(r*t) • J‖ := norm_add_le _ _
    _ ≤ 1+(r*t)*(r*a*t) := by
      rw [norm_smul,Real.norm_of_nonneg hc]
      exact add_le_add (ContinuousLinearMap.norm_id_le) (mul_le_mul_of_nonneg_left hJ hc)
    _ = _ := by ring

end
end ColdStartV13.GainHeatCenterMultiplier
