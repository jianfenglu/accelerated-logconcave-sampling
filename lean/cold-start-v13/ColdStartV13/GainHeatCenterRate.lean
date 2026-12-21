import ColdStartV13.GainHeatCenterMultiplier
import ColdStartV13.GainActualForwardClock

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open ColdStartV13.GainFirstBounds ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open ColdStartV13.GainHeatCenterMultiplier

namespace ColdStartV13.GainHeatCenterRate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
theorem v13_gain_center_rate_norm {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t)
    (t : ℝ) (ht : t ∈ Icc 0 s) (x w : E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let ρ := r*Real.sqrt (1-t^2)
    let c := r*t
    let J := fderiv ℝ (fun y => A t y w) x
    let B := ContinuousLinearMap.id ℝ E + c • J
    let H := fderiv ℝ (f ρ) (x+c • A t x w)
    ‖r • J+c • (-r • H.comp B)‖ ≤ a*r^2*t*(2+a*c^2) := by
  intro F f ρ c J B H
  have hJ : ‖J‖ ≤ r*a*t :=
    v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA t ht x w
  have hB : ‖B‖ ≤ 1+a*c^2 :=
    v13_gain_center_multiplier_norm hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA t ht x w
  have hc : 0 ≤ c := mul_nonneg hr.le ht.1
  have hρ : 0 < ρ := mul_pos hr (Real.sqrt_pos.mpr (by nlinarith [ht.2.trans_lt hs1, ht.1]))
  have hρ1 : ρ ≤ 1 :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith : 1-t^2 ≤ 1)) hr.le).trans_eq
      (mul_one _)).trans hr1
  have hH : ‖H‖ ≤ a := norm_fderiv_le_of_lipschitz ℝ
    (actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode ρ hρ hρ1)
  calc
    _ ≤ ‖r • J‖+‖c • (-r • H.comp B)‖ := norm_add_le _ _
    _ = r*‖J‖+c*(r*‖H.comp B‖) := by
      simp only [norm_smul,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg hc,
        norm_neg]
    _ ≤ r*(r*a*t)+c*(r*(a*(1+a*c^2))) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hJ hr.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le H B).trans (mul_le_mul hH hB (norm_nonneg _) ha.le))
          hr.le) hc)
    _ = _ := by dsimp [c]; ring

end
end ColdStartV13.GainHeatCenterRate
