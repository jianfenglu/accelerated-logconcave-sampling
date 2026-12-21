import ColdStartV13.VisitMovingInitialInverseJet
namespace ColdStartV13.VisitRootMomentumInverse
open Set MeasureTheory Filter
open scoped Topology BigOperators
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing
noncomputable section

theorem primitiveWeight_contDiff_three (p : ℕ) (hp : 1 ≤ p) (j : Clock p) :
    ContDiff ℝ 3 (fun v => primitiveWeight p hp v j) := by
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩
  let P := weightedFit (gridN p) (2^p) (Pi.single i 1)
  let F := fun v : ℝ => ∫ x in (0:ℝ)..v, P.eval x
  have hP : ContDiff ℝ 2 (fun x : ℝ => P.eval x) := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => simpa using hf.add hg
    | monomial n a => simpa using (contDiff_const (c:=a)).mul ((contDiff_id (E:=ℝ)).pow n)
  have hF (v : ℝ) : HasDerivAt F (P.eval v) v := intervalIntegral.integral_hasDerivAt_right
    (hP.continuous.intervalIntegrable _ _) hP.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hP.continuous.continuousAt
  have hs : ContDiff ℝ 3 F := by
    rw [show (3 : WithTop ℕ∞) = 2+1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hF x).differentiableAt,by simp,by simpa only [funext fun x => (hF x).deriv] using hP⟩
  exact contDiff_const.mul hs

theorem initialMomentumAt_contDiff_three {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1 ≤ p)
    (hF : ∀ j, ContDiff ℝ 3 (F.force (rootRadius p j))) : ContDiff ℝ 3 (initialMomentumAt F hp) := by
  have hR : ContDiff ℝ 3 (fun y : (ℝ×Space d)×Space d => rootRight p y.1.2 y.2) := by
    apply contDiff_pi.mpr
    intro i
    exact (contDiff_snd.comp contDiff_fst).add (contDiff_snd.const_smul _)
  have hT := solve_contDiff (rootMatrix p) (fun i => F.force (rootRadius p i))
    F.root_force_lip hF (by norm_num : (3 : WithTop ℕ∞) ≠ 0) F.root_row F.root_contract
  refine contDiff_snd.sub (ContDiff.sum fun j _ => ?_)
  exact ((primitiveWeight_contDiff_three p hp j).comp (contDiff_fst.comp contDiff_fst)).smul
    ((hF j).comp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p => Space d) j).contDiff.comp
      (hT.comp hR)))

end
end ColdStartV13.VisitRootMomentumInverse
#print axioms ColdStartV13.VisitRootMomentumInverse.initialMomentumAt_contDiff_three

