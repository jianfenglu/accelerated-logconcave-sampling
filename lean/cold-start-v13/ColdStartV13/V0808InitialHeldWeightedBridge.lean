import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBWeightedRay
import ColdStartV13.VisitFullArrayChart
import ColdStartV13.VisitNativeAncestralDensity

/-! Literal weighted native field on the same selected chart and old test vector.
The point inequality is from the checked weighted ray. This does not integrate
the sharp table or Gram price. -/
namespace ColdStartV13.V0808InitialHeldWeightedBridge
open Set MeasureTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitFullArrayChart (replaceRow read_replaceRow)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNRoot)
open ColdStartV13.V0808InitialHEBWeightedRay (cost)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (i : Fin n) (E : S≃S) (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z)
    (he : ∀ y,E y=replaceRow (lift (basis i)) (fun x z=>D x z) y)
    {s r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hr : r∈Icc (0:ℝ) 1) (Z : S→X) :
    ∀ y : S,
      let w := readBlock i y.2
      let J := potential C t w
      let hJ := (V0808InitialNativeSideHeat.actual C ht w).1
      let W := hNRoot J hJ (multiplier D s w) y.1 (r • Z y)
      ENNReal.ofReal (‖W‖^2) ≤ cost C t ((E.symm y).1,(readBlock i (E.symm y).2,Z y)) := by
  intro y w J hJ W
  let R := lift (d:=d) (basis i)
  let u := E.symm y
  have hIso : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit i)
  have hRead : R.adjoint=readBlock i := by
    apply ContinuousLinearMap.ext
    intro v
    ext a
    exact (basis_adjoint i v a).trans (readBlock_apply i v a).symm
  have hx : y.1=u.1 := by
    calc
      y.1=(E u).1 := congrArg Prod.fst (E.apply_symm_apply y).symm
      _=(replaceRow (lift (basis i)) (fun x z=>D x z) u).1 :=
        congrArg Prod.fst (he u)
      _=u.1 := rfl
  have hz : w=D u.1 (readBlock i u.2) := by
    change readBlock i y.2=D u.1 (readBlock i u.2)
    calc
      _ = readBlock i (E u).2 :=
        congrArg (fun z : S=>readBlock i z.2) (E.apply_symm_apply y).symm
      _ = _ := by rw [←hRead,he,read_replaceRow R hIso]
  rw [show W=hNRoot (potential C t w) (V0808InitialNativeSideHeat.actual C ht w).1
    (multiplier D s w) y.1 (r • Z y) from rfl,hx,hz]
  exact V0808InitialHEBWeightedRay.actual C ht D hD hs u.1 (readBlock i u.2) (Z y) hr

end
end ColdStartV13.V0808InitialHeldWeightedBridge
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedBridge.actual
#print axioms ColdStartV13.V0808InitialHeldWeightedBridge.actual
