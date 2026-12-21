import ColdStartV13.VisitGaussianV0704Step29AncestorRequests

namespace ColdStartV13.VisitGaussianV0704Step30ParentReplay
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeRequestLayout
open ColdStartV13.VisitGaussianOffTreeCompareSupport ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests
noncomputable section
variable {d : ℕ}

private def readRef (C : Data d) (k : ℕ) (c : Config C.p d) (a : Addr C.p×ℝ) :=
  ((referCfg c a.1).map (nativeSupport C k)).getD []

private theorem readRef_eq (C : Data d) (k : ℕ) {a b : Config C.p d}
    (L : layout a=layout b) (j : Addr C.p×ℝ) :
    readRef C k a j=readRef C k b j := by
  unfold readRef
  have h := VisitGaussianOffTreeLayout.reference L j.1
  cases e : referCfg a j.1 with
  | none =>
    cases e' : referCfg b j.1 with
    | none => rfl
    | some y =>
      rw [e,e'] at h
      cases h
  | some x =>
    cases e' : referCfg b j.1 with
    | none =>
      rw [e,e'] at h
      cases h
    | some y =>
      rw [e,e'] at h
      have hXY : layout x=layout y := Option.some.inj h
      change nativeSupport C k x=nativeSupport C k y
      unfold nativeSupport
      exact requests_eq C.q C.L (fun _=>0) (fun _=>0) (fun _ _=>0) (fun _ _=>0) k hXY

/-- Erasing the formal center does not change any already paid
original parent address, including its full reference subtrees. -/
theorem layout_paid (C : Data d) (k : ℕ) {a b : Config C.p d} (L : layout a=layout b) :
    paidHere C k a=paidHere C k b := by
  have ht : a.task=b.task := congrArg Layout.task L
  have hp : a.path=b.path := congrArg Layout.path L
  have hOwn : requests [a]=requests [b] := by
    simp only [requests,List.flatMap_singleton,ht,hp]
  have hRefs : (activeRefs a.row).flatMap (readRef C k a)=
      (activeRefs b.row).flatMap (readRef C k b) := by
    rw [VisitGaussianOffTreeLayout.active L]
    exact List.flatMap_congr (fun j _=>readRef_eq C k L j)
  unfold paidHere
  simp only [referenceEntries,List.flatMap_map]
  exact congrArg₂ List.append hOwn hRefs

end
end ColdStartV13.VisitGaussianV0704Step30ParentReplay
#print axioms ColdStartV13.VisitGaussianV0704Step30ParentReplay.layout_paid
