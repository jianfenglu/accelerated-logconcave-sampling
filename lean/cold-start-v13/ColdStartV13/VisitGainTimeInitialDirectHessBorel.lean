import ColdStartV13.VisitGainTimeInitialDirectBorel
import ColdStartV13.VisitGainTimeInitialHessianBorel

/-! Spectral fibration separate from the already explicit native
clock/lag/velocity field regularity, so the L² price never waits on
the Hessian-root package. -/
namespace ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => TestParam d

def HessRoot (C : Data d) (q : A) : X→L[ℝ]X :=
  VisitGainTimeInitialHessianBorel.root C (q.1,centre C (clipped q))

theorem HessRoot_cont (C : Data d) : Continuous (HessRoot C) := by
  have ht : Continuous (Prod.fst : A→ℝ) := continuous_fst
  have hC : Continuous (fun q : A => centre C (clipped q)) :=
    (centre_cont C).comp clipped_cont
  exact (VisitGainTimeInitialHessianBorel.root_continuous C).comp (ht.prodMk hC)

#print axioms HessRoot_cont
end
end ColdStartV13.VisitGainTimeInitialDirectBorel
