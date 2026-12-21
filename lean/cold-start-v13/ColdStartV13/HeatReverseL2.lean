import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatWeightedDissipation
import ColdStartV13.HeatDissipationEndpoints
import ColdStartV13.HeatFlowSpeed
import ColdStartV13.ConvexGibbsFirstMoment

/-! Terminal normalization and the canonical reverse-heat L² estimate
from the weighted dissipation identity. -/
namespace ColdStartV13.HeatReverseL2
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatProbabilityTransport ColdStartV13.HeatFlowSpeed
open ColdStartV13.TransportFromLSI ColdStartV13.BoundedBackwardHeat
open ColdStartV13.HeatLagrangianDerivative ColdStartV13.HeatDissipationEndpoints
open ColdStartV13.HeatWeightedDissipation ColdStartV13.ConvexGibbsFirstMoment
open scoped NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The precise L² estimate used between the weighted dissipation identity
and entropy duality. Uses the actual heat flow, not a premise supplying a
transport inequality. -/
theorem heat_probability_reverse_L2 {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {b : ℝ} (hb : 0 < b) :
    ∃ T : ℝ → E ≃ E, T 0 = Equiv.refl E ∧
      (∀ t ∈ Icc 0 b, LipschitzWith 1 (T t).symm) ∧
      (∀ t ∈ Icc 0 b, LipschitzWith ⟨Real.exp ((L:ℝ)/2*t), (Real.exp_pos _).le⟩ (T t)) ∧
      (∀ x t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun s => T s x) (heatVelocity U t (T t x)) (Icc 0 b) t) ∧
      (∀ t ∈ Icc 0 b, Measure.map (T t) (gibbs U) = heatLaw (gibbs U) t) ∧
      (∀ φ : E →ᵇ ℝ, ∀ hTi : Continuous (T b).symm,
        ∫ x, Real.exp (2*hopfLaxAt φ b x)*
          applyHeat (terminalTest (T b) hTi φ) b x^2 ∂gibbs U ≤ 1) := by
  obtain ⟨T,hT0,hTi,hTL,hT,hMap⟩ := actual_heat_probability_transport hU hconv hLip hi hb
  refine ⟨T,hT0,hTi,hTL,hT,hMap,fun φ hTb => ?_⟩
  let h := terminalTest (T b) hTb φ
  let q := gibbs U
  let : IsProbabilityMeasure q := gibbs_probability hi
  have hMoment := convex_gibbs_first_moment hU.continuous hconv hi
  obtain ⟨M,hM,hM0,hvel⟩ := heatFlow_speed_integrable hU hconv hLip hi hMoment hb T hTL hT
  have hTco (u : ℝ) (hu : u ∈ Icc 0 b) : Continuous (T u : E → E) :=
    (hTL u hu).continuous
  have hTC (u : ℝ) (hu : u ∈ Ioo 0 b) (x : E) :
      HasDerivAt (fun v => T v x) (heatVelocity U u (T u x)) u :=
    (hT x u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hwC (u : ℝ) : Continuous (heatVelocity U u) :=
    (heatVelocity_spatial_lipschitz hU hconv hLip hi u).continuous
  have hCo : ContinuousOn (closedEnergy q T φ h b) (Icc 0 b) :=
    closedEnergy_continuousOn q T φ h b hTco (fun x u hu => (hT x u hu).continuousWithinAt)
  let D := fun s => ∫ x, lagrangianRate T (heatVelocity U) φ h b s x ∂q
  have hIn (s : ℝ) (hs : s ∈ Ioo 0 b) :
      HasDerivAt (closedEnergy q T φ h b) (D s) s ∧ 0 ≤ D s := by
    obtain ⟨hd,hD⟩ := weighted_reverse_heat_dissipation hi T φ h hs
      (fun u hu => hTco u (Ioo_subset_Icc_self hu)) (hwC s) hTC
      (hTi s (Ioo_subset_Icc_self hs)) (hMap s (Ioo_subset_Icc_self hs))
      M hM hM0 (fun u hu => hvel u (Ioo_subset_Icc_self hu))
    refine ⟨hd.congr_of_eventuallyEq ?_,(integral_nonneg fun y => mul_nonneg
      (Real.exp_pos _).le (sq_nonneg _)).trans hD⟩
    filter_upwards [Iio_mem_nhds hs.2] with u hu
    unfold closedEnergy lagrangianIntegrand
    simp only [q,closedHopfLax,ite_eq_left (sub_pos.mpr (show u < b from hu))]
  have hmon : MonotoneOn (closedEnergy q T φ h b) (Icc 0 b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hCo
    · intro u hu
      rw [interior_Icc] at hu ⊢
      exact (hIn u hu).1.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hIn u hu).2
  have hv := hmon (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  have hc : closedEnergy q T φ h b 0 =
      ∫ x, Real.exp (2*hopfLaxAt φ b x)*applyHeat h b x^2 ∂q := by
    unfold closedEnergy
    simp only [sub_zero,closedHopfLax,ite_eq_left hb,hT0,Equiv.refl_apply]
  rw [hc,show closedEnergy q T φ h b b = 1 from closedEnergy_terminal q T φ b hTb] at hv
  exact hv

end
end ColdStartV13.HeatReverseL2

#assert_standard_axioms ColdStartV13.HeatReverseL2.heat_probability_reverse_L2
#print axioms ColdStartV13.HeatReverseL2.heat_probability_reverse_L2
