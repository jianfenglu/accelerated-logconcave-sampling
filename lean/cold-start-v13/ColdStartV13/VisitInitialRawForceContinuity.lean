import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialRawForcePieces
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitUniformFamilyLift
import ColdStartV13.VisitActualMovingChartControls

namespace ColdStartV13.VisitInitialRawForceContinuity
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitJetPolyPrice
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitInitialRawForcePieces
open scoped Topology
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n
local notation "J" => Icc (0:ℝ) (1/2)

/-- Actual joint-continuous initial output force and uniform raw
polynomial growth over its closed physical time interval. The
required chart controls are the exact already named original ones.
No numerical smallness is charged here, only real integrability
for the signed expectation. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (e : ℝ→E≃E)
    (he : let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
      let hp := (scheduled_row_inputs hA hK hdy hCut).1
      ∀t∈IntTime,∀y,e t y=chartT F hp R (t,y)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let Q := fun a : ℝ×E=>Fout F a.1 a.2.1 (R.adjoint a.2.2)
    ContinuousOn Q (J ×ˢ (univ : Set E)) ∧
      Family (fun t : J=>fun y=>Q (t.val,y)) := by
  intro F Q
  let hp := (scheduled_row_inputs hA hK hdy hCut).1
  let T := chartT F hp R
  have hc := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hSmooth := actual_force_rows hA hK hdy hCut hk hSC hU hLip x₀ hmode
  have hT : Continuous T := (chart_smooth F hp hSmooth R).continuous
  have hfam : Family (fun t : J=>fun y=>T (t.val,y)) := by
    apply close_family T hT
    rw [show (fun t : IntTime=>fun y=>T (t.val,y))=(fun t=>⇑(e t.val))
      from funext (fun t=>(funext (he t.val t.property)).symm)]
    exact hc.growth.1
  let M := fun a : ℝ×E=>VisitInitialReferencePDE.center R a.1 (T a)
  obtain ⟨hM,hMF⟩ := center_family R T hT hfam
  have hRead (a : ℝ×E) :
      M a=a.2.1+a.1 • B F a.1 a.2.1 (R.adjoint a.2.2) := by
    change (T a).1+a.1 • R.adjoint (T a).2=_
    rw [show T a=replaceRow R (fun x z=>initialMomentumAt F hp ((2*a.1,x),z)) a.2 from rfl,
      read_replaceRow R hR,initial_is_b F hp]
    rfl
  have hFC : ContinuousOn (Function.uncurry F.force) (Ioi (0:ℝ) ×ˢ (univ : Set X)) := by
    rw [show F.force=meanForce (gibbs (scaledPotential U (Precision.a A K)))
        (scaledPotential U (Precision.a A K)) from
      funext (literal_force hA hK hdy hCut hk hSC hU hLip x₀ hmode)]
    exact (actual_meanForce_joint_smooth hk (Precision.a_pos (A:=A) (K:=K) (by omega))
      hU hSC hLip x₀ hmode 1).continuousOn
  obtain ⟨hForce,hB⟩ := frame_force F hFC
  have hEq : Q=fun a=>F.force (rad a.1) (M a) := by
    funext a
    simp only [Q,Fout,hRead,rad]
  rw [hEq]
  exact ⟨hForce.comp (continuous_fst.prodMk hM).continuousOn
    (fun a ha=>⟨ha.1,mem_univ _⟩),hB.pull hMF⟩

#print axioms actual
end
end ColdStartV13.VisitInitialRawForceContinuity
