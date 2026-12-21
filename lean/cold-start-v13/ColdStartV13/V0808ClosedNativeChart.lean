import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitRootMomentumThirdJet
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitSparePhysical

/-! The literal physical initial momentum chart, including both closed
clock endpoints. Its inverse has no dependency on the old phase density,
and no measurable family of likelihood versions is chosen here. -/
namespace ColdStartV13.V0808ClosedNativeChart
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitFullArrayChart
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def root : X→L[ℝ]ArraySpace (n+1) d := lift (basis (0:Fin (n+1)))

def momentum (C : Data d) (v : ℝ) (x z : X) : X :=
  z - ∑ j, primitiveWeight C.p C.p1 v j • C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)

def slice (C : Data d) (t : ℝ) (y : S) : S :=
  replaceRow root (fun x z=>momentum C (2*t) x z) y

theorem smooth (C : Data d) :
    ∃ e : ℝ→S≃S,∀t∈Icc (0:ℝ) (1/2),
      (∀y,e t y=slice C t y) ∧ ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hR : ((root (d:=d) (n:=n)).adjoint).comp root=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit _)
  have hOne (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
      ∃ f : S≃S,(∀y,f y=slice C t y) ∧ ContDiff ℝ 3 f ∧ ContDiff ℝ 3 f.symm := by
    have ht' : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    obtain ⟨D,hD,_,hS,hI⟩ := actual_initial_momentum_diffeomorphism_three
      (depth:=0) hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) ht'
    let f : S≃S := rowEquiv root hR D
    have hEq : (fun x z=>momentum C (2*t) x z)=(fun x z=>D x z) :=
      funext (fun x=>funext (fun z=>(hD x z).symm))
    refine ⟨f,fun y=>?_,?_,?_⟩
    · change replaceRow root (fun x z=>D x z) y=
        replaceRow root (fun x z=>momentum C (2*t) x z) y
      exact (congrArg (fun g : X→X→X=>replaceRow root g y) hEq).symm
    · exact replaceRow_smooth_three root (fun x=>⇑(D x)) hS
    · exact replaceRow_smooth_three root (fun x=>⇑(D x).symm) hI
  let e := fun t : ℝ=>if ht : t∈Icc (0:ℝ) (1/2) then Classical.choose (hOne t ht) else Equiv.refl S
  refine ⟨e,?_⟩
  intro t ht
  simpa only [e,dite_eq_left ht] using Classical.choose_spec (hOne t ht)

theorem zero (C : Data d) (y : S) : slice C 0 y=y := by
  have hm (x z : X) : momentum C 0 x z=z := by
    simp [momentum,primitiveWeight]
  simp [slice,replaceRow,hm]

theorem half (C : Data d) (y : S) :
    slice C (1/2) y=replaceRow root (fun x z=>momentum C 1 x z) y := by
  unfold slice
  rw [show (2:ℝ)*(1/2)=1 by norm_num]

end
end ColdStartV13.V0808ClosedNativeChart

#assert_standard_axioms ColdStartV13.V0808ClosedNativeChart.smooth
#print axioms ColdStartV13.V0808ClosedNativeChart.smooth
#assert_standard_axioms ColdStartV13.V0808ClosedNativeChart.zero
#print axioms ColdStartV13.V0808ClosedNativeChart.zero
#assert_standard_axioms ColdStartV13.V0808ClosedNativeChart.half
#print axioms ColdStartV13.V0808ClosedNativeChart.half
