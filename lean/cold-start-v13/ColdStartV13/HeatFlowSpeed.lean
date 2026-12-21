import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatProbabilityTransport

/-! Linear growth of the actual heat characteristic speed on every
compact time interval. -/
namespace ColdStartV13.HeatFlowSpeed
open Set Filter Topology MeasureTheory
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatFlowVelocityTime ColdStartV13.GibbsCurvature
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heatFlow_speed_integrable {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hm : Integrable (fun x : E => x) (gibbs U))
    {b : ℝ} (hb : 0 < b) (T : ℝ → E ≃ E)
    (hTL : ∀ t ∈ Icc 0 b, LipschitzWith ⟨Real.exp ((L:ℝ)/2*t),(Real.exp_pos _).le⟩ (T t))
    (hT : ∀ x t, t ∈ Icc 0 b →
      HasDerivWithinAt (fun s => T s x) (heatVelocity U t (T t x)) (Icc 0 b) t) :
    ∃ M : E → ℝ, Integrable M (gibbs U) ∧ (∀ x, 0 ≤ M x) ∧
      ∀ t ∈ Icc 0 b, ∀ x, ‖heatVelocity U t (T t x)‖ ≤ M x := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  have hww := (heatVelocity_time_continuousOn hU.differentiable_one hconv hLip hi 0).mono
    (show Icc (0:ℝ) b ⊆ Ici 0 from fun _ h => h.1)
  have hTT : ContinuousOn (fun t => T t (0:E)) (Icc 0 b) :=
    fun t ht => (hT 0 t ht).continuousWithinAt
  have hN : (Icc (0:ℝ) b).Nonempty := ⟨0,left_mem_Icc.mpr hb.le⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn hN hww.norm
  obtain ⟨c,_,hc⟩ := isCompact_Icc.exists_isMaxOn hN hTT.norm
  let A := ‖heatVelocity U a 0‖
  let C := ‖T c (0:E)‖
  let P := (L:ℝ)/2
  let Q := Real.exp (P*b)
  let M := fun x : E => (P*Q)*‖x‖+(P*C+A)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := (Real.exp_pos _).le
  refine ⟨M,(hm.norm.const_mul (P*Q)).add (integrable_const _),fun x => by dsimp [M,A,C]; positivity,
    fun t ht x => ?_⟩
  have hF := (heatVelocity_spatial_lipschitz hU hconv hLip hi t).dist_le_mul (T t x) 0
  have hTn := (hTL t ht).dist_le_mul x 0
  have hE : Real.exp (P*t) ≤ Q := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hP)
  have htN : ‖T t x‖ ≤ Q*‖x‖+C := by
    have hh : ‖T t x-T t 0‖ ≤ Real.exp (P*t)*‖x‖ := by
      rw [dist_eq_norm,dist_eq_norm,sub_zero] at hTn
      exact hTn
    exact (norm_le_norm_sub_add (T t x) (T t 0)).trans
      (add_le_add (hh.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))) (hc ht))
  have hF' : ‖heatVelocity U t (T t x)-heatVelocity U t 0‖ ≤ P*‖T t x‖ := by
    simpa only [dist_eq_norm,sub_zero,NNReal.coe_div,NNReal.coe_ofNat] using hF
  calc
    _ ≤ ‖heatVelocity U t (T t x)-heatVelocity U t 0‖+‖heatVelocity U t 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ P*(Q*‖x‖+C)+A := add_le_add (hF'.trans (mul_le_mul_of_nonneg_left htN hP)) (ha ht)
    _ = M x := by dsimp [M]; ring

end
end ColdStartV13.HeatFlowSpeed

#assert_standard_axioms ColdStartV13.HeatFlowSpeed.heatFlow_speed_integrable
#print axioms ColdStartV13.HeatFlowSpeed.heatFlow_speed_integrable
