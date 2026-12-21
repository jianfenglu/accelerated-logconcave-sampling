import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatProbabilityFlow
import ColdStartV13.PosteriorHessianContinuity

/-! Joint positive-time spatial Jacobian of the actual heat velocity.
This uses joint continuity of Gaussian-smoothed normalized covariance,
rather than imposing differentiability of the initial Gibbs Hessian. -/
namespace ColdStartV13.HeatFlowPositiveJacobian
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatFlowVelocityTime
open ColdStartV13.HeatEquation ColdStartV13.GibbsCurvature
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.GaussianConvolution
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def jacobian (U : E → ℝ) (p : ℝ×E) : E →L[ℝ] E :=
  (1/2:ℝ) • ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs U) (Real.sqrt p.1))) p.2))

theorem heatVelocity_hasFDerivAt {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatVelocity U t) (jacobian U (t,x)) x := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let P := smoothedPotential (gibbs U) (Real.sqrt t)
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff _ (Real.sqrt_pos.mpr ht)
  have hD := ((hP.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  let M : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : heatVelocity U t = fun z => (1/2:ℝ) • M (fderiv ℝ P z) := by
    funext z
    rw [heatVelocity,ite_eq_left ht, heatPotential_eq_smoothed (gibbs U) ht]
    rfl
  rw [he]
  exact ((M.hasFDerivAt.comp x hD).const_smul (1/2:ℝ))

theorem heatVelocity_jacobian_continuousAt {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : ℝ×E) (hp : 0 < p.1) : ContinuousAt (jacobian U) p := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let a := fun q : ℝ×E => (Real.sqrt q.1,q.2)
  have ha : Continuous a := (Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd
  have h := (smoothed_hessian_continuousAt (gibbs U) (a p)
    (Real.sqrt_pos.mpr hp)).comp ha.continuousAt
  let M : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (continuousAt_const.clm_comp h).const_smul (1/2:ℝ)

theorem heatVelocity_joint_continuousOn {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    ContinuousOn (Function.uncurry (heatVelocity U)) (Ici (0:ℝ) ×ˢ (univ : Set E)) := by
  rintro ⟨t,x⟩ hx
  have ht : t ∈ Ici (0:ℝ) := hx.1
  have hc := heatVelocity_time_continuousOn hU.differentiable_one hconv hLip hi x t ht
  have hc' : ContinuousWithinAt (fun q : ℝ×E => heatVelocity U q.1 x)
      (Ici (0:ℝ) ×ˢ (univ : Set E)) (t,x) :=
    hc.comp (f:=Prod.fst) (x:=(t,x)) continuous_fst.continuousWithinAt
      (show MapsTo (Prod.fst : ℝ×E → ℝ) (Ici (0:ℝ) ×ˢ univ) (Ici (0:ℝ)) from fun _ h => h.1)
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousWithinAt_iff.mp hc' (ε/2) (by positivity)
  let C : ℝ := max 1 ((L:ℝ)/2)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨min δ (ε/(2*C)),lt_min hδ (by positivity),?_⟩
  rintro ⟨s,y⟩ hs hdy
  have hdy' : max (dist s t) (dist y x) < min δ (ε/(2*C)) := hdy
  have hsδ : dist (s,y) (t,x) < δ := hdy.trans_le (min_le_left ..)
  have hyδ := (le_max_right (dist s t) (dist y x)).trans_lt
    (hdy'.trans_le (min_le_right ..))
  have hsp := (heatVelocity_spatial_lipschitz hU hconv hLip hi s).dist_le_mul y x
  have hsp' : dist (heatVelocity U s y) (heatVelocity U s x) < ε/2 := by
    calc
      _ ≤ C*dist y x := hsp.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
      _ < C*(ε/(2*C)) := mul_lt_mul_of_pos_left hyδ hC
      _ = ε/2 := by field_simp
  change dist (heatVelocity U s y) (heatVelocity U t x) < ε
  linarith [(dist_triangle (heatVelocity U s y) (heatVelocity U s x) (heatVelocity U t x)).trans_lt
    (add_lt_add hsp' (hb hs hsδ))]
end
end ColdStartV13.HeatFlowPositiveJacobian

#assert_standard_axioms ColdStartV13.HeatFlowPositiveJacobian.heatVelocity_hasFDerivAt
#print axioms ColdStartV13.HeatFlowPositiveJacobian.heatVelocity_hasFDerivAt
#assert_standard_axioms ColdStartV13.HeatFlowPositiveJacobian.heatVelocity_jacobian_continuousAt
#print axioms ColdStartV13.HeatFlowPositiveJacobian.heatVelocity_jacobian_continuousAt
