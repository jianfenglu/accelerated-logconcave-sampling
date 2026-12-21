import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitInitialMomentumTimeThirdJet
import ColdStartV13.VisitInitialOutputMarkedEnergy
import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitCoefficientConcreteInitial
import ColdStartV13.VisitTimeChartJacobi

namespace ColdStartV13.V0808DirectPositiveClockJac
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialPhysicalMarks
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ClockScheduledPathRenderer (initialB)
open ColdStartV13.VisitInitialMarkedReadWeights (identityReads)
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitTimeChartJacobi
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)

/-- Original fitted clock's root output, jointly in physical t, X and Z. -/
def root (C : Data d) (y : ℝ×(X×X)) : X :=
  B C.frame y.1 y.2.1 y.2.2

/-- Exact physical displacement in the block chart used by the original
Gaussian score and tape. Keeping t here lets us price the spatial jet
jointly, rather than merely separately at each frozen clock. -/
def displacement (C : Data d) (a : ℝ×W) : W :=
  includeBlock true (VisitInitialPhysicalMarks.read C.frame a.1 false a.2)

theorem root_smooth (C : Data d) : ContDiff ℝ 3 (root C) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hRows (j : Clock C.p) : ContDiff ℝ 3 (C.frame.force (rootRadius C.p j)) := by
    change ContDiff ℝ 3 ((ScheduledComparisonLaw.posteriorFrame hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode).force (rootRadius (C.s*C.A) j))
    exact actual_force_rows (A:=C.A) (K:=C.k) (s:=C.s)
      hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode j
  let r : ℝ×(X×X)→(ℝ×X)×X := fun a=>((2*a.1,a.2.1),a.2.2)
  have hTime : ContDiff ℝ 3 (fun a : ℝ×(X×X)=>2*a.1) :=
    contDiff_const.mul contDiff_fst
  have hr : ContDiff ℝ 3 r :=
    (hTime.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)
  have h := (initialMomentumAt_contDiff_three C.frame C.p1 hRows).comp hr
  have he : initialMomentumAt C.frame C.p1 ∘ r=root C := by
    funext a
    change initialMomentumAt C.frame C.p1 ((2*a.1,a.2.1),a.2.2)=
      initialB C.frame (identityReads C.p X) (2*a.1) a.2
    simp [initialMomentumAt,initialB,identityReads,
      VisitFreshLiteralThird.weights_convert C.p C.p1,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [he] at h
  exact h

theorem displacement_smooth (C : Data d) : ContDiff ℝ 3 (displacement C) := by
  let r : ℝ×W→ℝ×(X×X) := fun y=>(y.1,(projectBlock false y.2,projectBlock true y.2))
  let Px : W→L[ℝ]X := projectBlock false
  let Pz : W→L[ℝ]X := projectBlock true
  have hS : ContDiff ℝ 3 (Prod.snd : ℝ×W→W) := contDiff_snd
  have hx : ContDiff ℝ 3 (fun y : ℝ×W=>Px y.2) := Px.contDiff.comp hS
  have hz : ContDiff ℝ 3 (fun y : ℝ×W=>Pz y.2) := Pz.contDiff.comp hS
  have hr : ContDiff ℝ 3 r := contDiff_fst.prodMk (hx.prodMk hz)
  have hB := (root_smooth C).comp hr
  change ContDiff ℝ 3 (includeBlock true ∘ fun y=>root C (r y)-projectBlock true y.2)
  exact (includeBlock true).contDiff.comp (hB.sub hz)

theorem spatial_displacement (C : Data d) (t : ℝ) (y : W) :
    jac (displacement C) t y=
      fderiv ℝ (includeBlock true ∘ VisitInitialPhysicalMarks.read C.frame t false) y :=
  (jac_slice ((displacement_smooth C).differentiable (by norm_num)) t y).symm

#print axioms root_smooth
#print axioms displacement_smooth
#print axioms spatial_displacement
end
end ColdStartV13.V0808DirectPositiveClockJac

#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockJac.root_smooth
#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockJac.displacement_smooth
#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockJac.spatial_displacement
