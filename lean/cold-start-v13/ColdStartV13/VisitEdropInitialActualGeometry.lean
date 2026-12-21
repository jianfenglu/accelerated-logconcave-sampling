import ColdStartV13.VisitEdropInitialChartContinuity
import ColdStartV13.VisitInitialEntropyJointSource
import ColdStartV13.VisitInitialOperationalNeumannBound

namespace ColdStartV13.VisitEdropInitialActualGeometry
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.FisherHeatPointwise
open ColdStartV13.GainActualForwardClock ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.VisitInitialOperationalNeumannBound
open ColdStartV13.VisitEdropInitialRootGeometry
noncomputable section
variable {d m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A₀" => ℝ×(X×X)
local notation "I" => Icc (0:ℝ) (1/2)

private theorem jointForce (C : Data d) :
    ContinuousOn (Function.uncurry C.frame.force) (Ioi (0:ℝ) ×ˢ (univ : Set X)) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have he : C.frame.force=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) :=
    funext (literal_force hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode)
  rw [he]
  exact (actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1).continuousOn

private theorem blocks_from_B (F : Frame m q L X)
    (hB : ContDiff ℝ 3 (fun a : A₀=>B F a.1 a.2.1 a.2.2)) :
    Continuous (fun a : A₀=>fderiv ℝ (B F a.1 a.2.1) a.2.2-1) ∧
    Continuous (fun a : A₀=>fderiv ℝ (fun x=>B F a.1 x a.2.2) a.2.1) := by
  let B' := fun a : A₀=>B F a.1 a.2.1 a.2.2
  change ContDiff ℝ 3 B' at hB
  let IZ : X→L[ℝ](ℝ×(X×X)) := (0 : X→L[ℝ]ℝ).prod ((0 : X→L[ℝ]X).prod (ContinuousLinearMap.id ℝ X))
  let IX : X→L[ℝ](ℝ×(X×X)) := (0 : X→L[ℝ]ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X→L[ℝ]X))
  have hZ (a : ℝ×(X×X)) : fderiv ℝ (B F a.1 a.2.1) a.2.2=(fderiv ℝ B' a).comp IZ := by
    have hI : HasFDerivAt (fun w : X=>(a.1,(a.2.1,w))) IZ a.2.2 :=
      (hasFDerivAt_const a.1 a.2.2).prodMk
        ((hasFDerivAt_const a.2.1 a.2.2).prodMk (hasFDerivAt_id a.2.2))
    exact (((hB.differentiable (by norm_num) a).hasFDerivAt).comp a.2.2 hI).fderiv
  have hX (a : ℝ×(X×X)) : fderiv ℝ (fun x=>B F a.1 x a.2.2) a.2.1=(fderiv ℝ B' a).comp IX := by
    have hI : HasFDerivAt (fun x : X=>(a.1,(x,a.2.2))) IX a.2.1 :=
      (hasFDerivAt_const a.1 a.2.1).prodMk
        ((hasFDerivAt_id a.2.1).prodMk (hasFDerivAt_const a.2.2 a.2.1))
    exact (((hB.differentiable (by norm_num) a).hasFDerivAt).comp a.2.1 hI).fderiv
  simp_rw [hZ,hX]
  have hb := hB.continuous_fderiv (by norm_num)
  exact ⟨(((compL ℝ X (ℝ×(X×X)) X).flip IZ).continuous.comp hb).sub continuous_const,
    ((compL ℝ X (ℝ×(X×X)) X).flip IX).continuous.comp hb⟩

theorem actual (C : Data d) :
    Continuous (physicalForce C.frame) ∧ Continuous (physicalRootK C.frame) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hB₃ : ContDiff ℝ 3 (fun a : A₀=>B C.frame a.1 a.2.1 a.2.2) :=
    VisitInitialEntropyJointSource.root_smooth C
  have hB := hB₃.continuous
  obtain ⟨hS,hD⟩ := blocks_from_B C.frame hB₃
  have hCap (t : ℝ) (ht : t∈I) (x z : X) : ‖fderiv ℝ (B C.frame t x) z-1‖≤(1/256:ℝ) :=
    (actual_blocks_small hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode t ht x z).1
  exact ⟨force_cont C.frame hB (jointForce C),rootK_cont C.frame hS hD hCap⟩

end
end ColdStartV13.VisitEdropInitialActualGeometry
#print axioms ColdStartV13.VisitEdropInitialActualGeometry.actual
