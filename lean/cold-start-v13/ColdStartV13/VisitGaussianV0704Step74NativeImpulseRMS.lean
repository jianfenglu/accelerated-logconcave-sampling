import ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence
import ColdStartV13.VisitGaussianPhysicalLabels
import ColdStartV13.VisitGaussianV0704Step14CoupledImpulse

open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open private ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence.exec_task
  from ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence
namespace ColdStartV13.VisitGaussianV0704Step74NativeImpulseRMS
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianOffTreeReturnRMS (Priced)
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open ColdStartV13.VisitGaussianV0704Step12ComparisonLaw (ideal)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitGaussianV0704Step57WeightedReturns (Rerr)
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open ColdStartV13.VisitGaussianPhysicalLabels
open ColdStartV13.ComparisonTableRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

/-- Native RMS input to the sharp two-Gaussian TV step. This is the
original physically cache-backed impulse and the original
conditional comparison impulse, on exactly the same taped noise. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (cost : Priced.{0} C B 8)
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (b : ℝ) (t : ℕ) (g₁ g₂ : ℝ) :
    let ex:=executable C (grad C) X P b t g₁ g₂
    let co:=comparison C B X P b t g₁ g₂
    let J:=lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
    let ν : Measure (A C):=(stdGaussian (A C)).map (replaceProjection J P)
    HasLaw co ((ν.prod (stdGaussian (A C))).map (ideal C b X P)) μ ∧
      AEMeasurable ex μ ∧ Integrable (fun w=>‖ex w-co w‖^2) μ ∧
      (∫ w,‖ex w-co w‖^2 ∂μ)≤(|b| * (Precision.ε₀ C.A C.k)^3*M X P)^2 := by
  intro ex co J ν
  let g:=grad C
  let ε:=Precision.ε₀ C.A C.k
  have hε : 0<ε := pow_pos C.frame.q_pos _
  have hM : 0≤M X P := by unfold M;positivity
  have hLeaf := VisitGaussianV0704Step72WeightedSameTape.actual C B bank cost hmode₀ X P t g₁ g₂
  obtain ⟨W⟩:=VisitGaussianV0704Step57WeightedReturns.actual C B bank cost g (grad_lip C) X P t g₁ g₂
  have H := from_native_leaves C B bank g X P b t g₁ g₂ (mul_nonneg (pow_nonneg hε.le 3) hM)
  refine (H ?_).imp_right (fun h=>h.imp_right (fun h=>h.imp_right (fun h=>by
    exact h.trans_eq (congrArg (fun x : ℝ=>x^2) (mul_assoc _ _ _).symm))))
  intro j hj F
  have hLevel : j.1∈level C.p (C.k/2-1) := by
    rw [level_frontier]
    exact List.mem_map_of_mem hj
  obtain ⟨hi,hl⟩:=(level_mem j.1).mp hLevel
  obtain ⟨m,hm,hEnd⟩:=VisitGaussianV0704Step73PhysicalLeafOccurrence.fixed_leaf C B g X P t g₁ g₂
    j.1.1 hi j.1.2 hl
  have hv := (hLeaf m hm).2
  have he : F=err C B g X P t g₁ g₂ m.val := by
    funext w
    let n:=CNoise C P t g₁ g₂ w
    let z:=CRoot C P t g₁ g₂ w
    let v:=ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ m.val w
    have e := hEnd w
    have hk : v.1=0 := (rank_actual C B g n X z m.val).trans m.property
    have hh : j.1.2.length<C.k/2 := by have := C.k16;omega
    let f : ℕ→E := fun k=>
      (toLp 2 (VisitController.visit C.q C.L g n k v.2.2.exec).value : E)-
        (VisitGaussianOffTreeCompareVisit.visit C B n k v.2.2.cmp).ret
    let x:=execAt C g n X z j.1.1 j.1.2
    let s:=stateAt C B n X z j.1.1 j.1.2
    have hExec : (toLp 2 (VisitController.visit C.q C.L g n 0 v.2.2.exec).value : E)=
        toLp 2 (g x.row.center) := by
      have he : v.2.2.exec=x := e.1
      rw [he]
      have hT : x.task=.physical :=
        ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence.exec_task C g n X z j.1.1 j.1.2
      simp only [VisitController.visit,hT,reduceCtorEq,ite_false]
    have hCmp : (VisitGaussianOffTreeCompareVisit.visit C B n 0 v.2.2.cmp).ret=
        C.frame.physicalForce X z (Wmap C B n X z) (Gmap C n) j.1.1 j.1.2 := by
      have he : v.2.2.cmp=s := e.2
      exact (congrArg (fun u : State C.p d=>(VisitGaussianOffTreeCompareVisit.visit C B n 0 u).ret) he).trans
        (terminal C B g n X z j.1.1 j.1.2 hh).2
    have hZero : f 0=F w := congrArg₂ (fun y q : E=>y-q) hExec hCmp
    change F w=f v.1
    exact ((congrArg f hk).trans hZero).symm
  rw [he]
  exact ⟨W.finite m.val,hv⟩

end
end ColdStartV13.VisitGaussianV0704Step74NativeImpulseRMS
#print axioms ColdStartV13.VisitGaussianV0704Step74NativeImpulseRMS.actual
