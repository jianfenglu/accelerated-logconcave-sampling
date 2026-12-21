import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.GainFieldLipschitz

namespace ColdStartV13.VisitInitialActualForceRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitReducedInitialRow ColdStartV13.ComparisonTableBounds ColdStartV13.VisitRootMomentumInverse
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- Actual positional cotangent reference force at each physical
root input, including 0. This identifies the literal true Fout in
the original signed Fejér force test. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (t : ℝ) (ht : 0<1-t^2) (C : E≃E)
    (he : let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
      let hp := (scheduled_row_inputs hA hK hdy hCut).1
      ∀ y,C y=chartT F hp R (t,y)) (y : E) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let P := gibbs (scaledPotential U (Precision.a A K))
    let Z := R.adjoint y.2
    ∀v,forceRead P R t (C y) v=inner ℝ (Fout F t y.1 Z) v := by
  intro F P Z
  let hp := (scheduled_row_inputs hA hK hdy hCut).1
  have hC₀ : (C y).1=y.1 := by rw [he y];rfl
  have hC₁ : R.adjoint (C y).2=B F t y.1 Z := by
    rw [he y]
    exact (read_replaceRow R hR (fun x z=>initialMomentumAt F hp ((2*t,x),z)) y).trans
      (initial_is_b F hp t y.1 Z)
  have hc : VisitInitialReferencePDE.center R t (C y)=y.1+t • B F t y.1 Z := by unfold VisitInitialReferencePDE.center; rw [hC₀,hC₁]
  let G := scaledPotential U (Precision.a A K)
  let a₀ : NNReal := (Precision.a A K).toNNReal
  have ha : 0<Precision.a A K := Precision.a_pos (by omega : 1≤K)
  have hA₀ : (a₀:ℝ)=Precision.a A K := Real.coe_toNNReal _ ha.le
  have hGc : ContDiff ℝ 1 G := hU.comp (contDiff_id.const_smul (Real.sqrt _))
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  rw [hA₀] at hL
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode)
  have hMean (u : X) :
      -fderiv ℝ (logDensity P (1-t^2)) (VisitInitialReferencePDE.center R t (C y)) u=
      ⟪Fout F t y.1 Z,u⟫_ℝ := by
    have h := meanForce_read G hGc hL hZ R t ht (C y) u
    change -fderiv ℝ (logDensity P (1-t^2)) (VisitInitialReferencePDE.center R t (C y)) u=
      ⟪meanForce (gibbs G) G (√(1-t^2)) (VisitInitialReferencePDE.center R t (C y)),u⟫_ℝ at h
    rw [hc] at h
    rw [hc]
    unfold Fout
    rw [literal_force hA hK hdy hCut hk hSC hU hLip x₀ hmode]
    exact h
  exact hMean

#print axioms actual
end
end ColdStartV13.VisitInitialActualForceRead
