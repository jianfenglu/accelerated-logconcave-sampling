import ColdStartV13.VisitStackInitialWeighted
import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitFreshPhysicalSplit

namespace ColdStartV13.VisitStackInitialBankMatch
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitInitialPhysicalMarks
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.Quadrature ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

/-- Clock t=v/2 on the manuscript’s initial row. The coefficient
already contains the true half, with the sign fixed by B−Z. -/
theorem initial_weight_exact (hp : 1≤p) (v : ℝ) (j : Clock p) :
    initialWeight p (2*(v/2)) j = -(primitiveWeight p hp v j) := by
  have hj : j.val<order (gridN p)+1 := by rw [order_gridN p hp]; exact j.isLt
  rw [show 2*(v/2)=v by ring]
  unfold initialWeight primitiveWeight
  rw [dite_eq_left hj]
  ring

theorem physical_initial_read (F : Frame p q L E) (hp : 1≤p)
    (v : ℝ) (y : E×E) :
    VisitInitialPhysicalMarks.read F (v/2) false (twoBlock y) =
      -(∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve y.1 y.2 j)) := by
  unfold VisitInitialPhysicalMarks.read
  simp only [twoBlock_fst,twoBlock_snd]
  change initialB F (identityReads p E) (2*(v/2)) (y.1,y.2)-y.2=_
  unfold initialB identityReads
  simp only [ContinuousLinearMap.id_apply,add_sub_cancel_left]
  simp_rw [initial_weight_exact hp,neg_smul]
  rw [Finset.sum_neg_distrib]

/-- The initial primitive chart displacement really is that tested
weighted bank readout, not a fitted density surrogate. -/
theorem root_chart_read (F : Frame p q L E) (hp : 1≤p) (v : ℝ)
    (e : E→E≃E)
    (h : ∀ x z,e x z=z-∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j))
    (y : E×E) :
    e y.1 y.2-y.2=VisitInitialPhysicalMarks.read F (v/2) false (twoBlock y) := by
  rw [h,physical_initial_read F hp]
  abel

#print axioms root_chart_read
end
end ColdStartV13.VisitStackInitialBankMatch
