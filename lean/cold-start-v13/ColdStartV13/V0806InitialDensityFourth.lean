import ColdStartV13.V0806InitialChartFourth
import ColdStartV13.VisitLiteralTimeVelocity

/-! Export the strictly pinned initial fourth price to an independently
chosen chart, after proving it is the same actual native replacement. -/
namespace ColdStartV13.V0806InitialDensityFourth
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitSparePhysical (basis)
noncomputable section
variable {d h : ℕ}

abbrev Paid (C : Data d) (E : State d (M C.p h)≃State d (M C.p h)) (K : ℕ) : Prop :=
  V0806InitialChartFourth.Paid C h E K

theorem actual : ∃ K : ℕ, ∀ (C : Data d) {h : ℕ} (_height : C.H=h+1) {t : ℝ},
    t∈Icc (0:ℝ) (1/2) →∀ E : State d (M C.p h)≃State d (M C.p h),
    (∀y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y)) → Paid C E K := by
  obtain ⟨K,hK⟩ := V0806InitialChartFourth.actual (d:=d)
  refine ⟨K,?_⟩
  intro C h height t ht E he
  let k := slot (p:=C.p) (h:=h) none
  let r : Slots (M C.p h) 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨e,he₀,he₁,_,_,_,_,_,hRead,_,hPhys,_⟩ := V0806InitialAmbientJets.actual (h:=h) C k ht
  have eq : chart r hr e=E := Equiv.ext (fun y=>(hPhys y).trans (he y).symm)
  rw [←eq]
  exact hK C h height ht e he₀ he₁ hRead

#print axioms actual
end
end ColdStartV13.V0806InitialDensityFourth

#assert_standard_axioms ColdStartV13.V0806InitialDensityFourth.actual
