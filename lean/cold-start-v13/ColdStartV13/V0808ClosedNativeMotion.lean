import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeChart
import ColdStartV13.VisitInitialMomentumTimeThirdJet
import ColdStartV13.VisitInitialScheduledForceSmooth

/-! Joint original time/spatial regularity for the same closed-slice
native chart. The polynomial Fejer weights are the physical weights,
and the force rows remain the original smoothed posterior rows. -/
namespace ColdStartV13.V0808ClosedNativeMotion
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice root momentum)
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.ComparisonTableTree (rootRadius)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

theorem actual (C : Data d) : ContDiff ℝ 3 (fun z : ℝ×S=>slice C z.1 z.2) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hF (j : Clock C.p) : ContDiff ℝ 3 (C.frame.force (rootRadius C.p j)) :=
    VisitInitialScheduledForceSmooth.actual_force_rows hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode j
  let R := root (d:=d) (n:=n)
  have hRead : ContDiff ℝ 3 (fun z : ℝ×S=>R.adjoint z.2.2) :=
    R.adjoint.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hT : ContDiff ℝ 3 (fun z : ℝ×S=>((2*z.1,z.2.1),R.adjoint z.2.2)) :=
    (((contDiff_const (c:=(2:ℝ))).mul contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).prodMk hRead
  have hB := (initialMomentumAt_contDiff_three C.frame C.p1 hF).comp hT
  have hDef (v : ℝ) (x z : X) :
      momentum C v x z=initialMomentumAt C.frame C.p1 ((v,x),z) := rfl
  change ContDiff ℝ 3 (fun z : ℝ×S=>(z.2.1,z.2.2+
    R (momentum C (2*z.1) z.2.1 (R.adjoint z.2.2)-R.adjoint z.2.2)))
  simp only [hDef]
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add (R.contDiff.comp (hB.sub hRead)))

end
end ColdStartV13.V0808ClosedNativeMotion

#assert_standard_axioms ColdStartV13.V0808ClosedNativeMotion.actual
#print axioms ColdStartV13.V0808ClosedNativeMotion.actual
