import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialPositionChart
import ColdStartV13.VisitFullArrayThirdChart

/-! Transport the actual frozen-time fitted root witness into the
very original padded chart E supplied by the scheduled path. No
new E or equivalent replaceable retained law is chosen. -/
namespace ColdStartV13.V0808InitialPositionSelectedChart
open Set MeasureTheory
open scoped BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt primitiveWeight)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv replaceRow_smooth_three)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace n d
local notation "S" => (X × Y)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (i : Fin n) (E : S≃S) :
    let R := lift (d:=d) (basis i)
    (∀ y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    ∃ (D : X→X≃X) (θ : X→X≃ᵐX), (∀x z,D x z=θ x z) ∧
      (∀x z,θ x z=z-∑ j,primitiveWeight C.p C.p1 (2*t) j •
        C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)) ∧
      (∀x z,D x z=B C.frame t x z) ∧
      (∀x z,0<(fderiv ℝ (θ x) z).det) ∧
      ContDiff ℝ 3 (fun q : X×X=>D q.1 q.2) ∧
      ContDiff ℝ 3 (fun q : X×X=>(D q.1).symm q.2) ∧
      (∀y,E y=replaceRow R (fun x z=>D x z) y) ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm := by
  intro R he
  obtain ⟨D,hChart,hB,hLit,hD,hDi,hDet⟩ := V0808InitialPositionChart.actual C ht
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit i)
  let θ (x : X) : X≃ᵐX :=
    ⟨D x,(hD.continuous.comp (continuous_const.prodMk continuous_id)).measurable,
      (hDi.continuous.comp (continuous_const.prodMk continuous_id)).measurable⟩
  have hOn (y : S) : E y=replaceRow R (fun x z=>D x z) y := by
    rw [he y,show (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z))=(fun x z=>D x z) from
      funext (fun x=>funext (fun z=>(hChart x z).symm))]
  have hE : E=rowEquiv R hR D := Equiv.ext hOn
  refine ⟨D,θ,(fun _ _=>rfl),hLit,hB,hDet,hD,hDi,hOn,?_⟩
  rw [hE]
  exact ⟨replaceRow_smooth_three R (fun x=>⇑(D x)) hD,
    replaceRow_smooth_three R (fun x=>⇑(D x).symm) hDi⟩

end
end ColdStartV13.V0808InitialPositionSelectedChart

#assert_standard_axioms ColdStartV13.V0808InitialPositionSelectedChart.actual
#print axioms ColdStartV13.V0808InitialPositionSelectedChart.actual
