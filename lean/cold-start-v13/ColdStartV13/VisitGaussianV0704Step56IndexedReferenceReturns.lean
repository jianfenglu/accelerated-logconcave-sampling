import ColdStartV13.VisitGaussianV0704Step52FixedReferenceIndex
import ColdStartV13.VisitGaussianV0704Step54ForestCertificate
import ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy
import ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step56IndexedReferenceReturns
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeReferenceMass ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.VisitGaussianV0704Step13NativeError ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitGaussianV0704Step54ForestCertificate
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitScales WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

structure ReferenceRows (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) {b k : ℕ}
    (W : Tracked C P t g₁ g₂ b (k+1)) (j : I C B) where
  m : Ref W.cfg→I C B
  rank_child : ∀ i,rank (m i)=k
  returned : ∀ (w : Realization d) (i : Ref W.cfg),
    implReturn C g (CNoise C P t g₁ g₂ w) k (W.run w).exec (rowAt W.cfg i).1 -
      compReturn C B (CNoise C P t g₁ g₂ w) k (W.run w).cmp (rowAt W.cfg i).1 =
      err C B g X P t g₁ g₂ (m i) w
  origin : ∀ i,∃ s,0<s ∧ s≤cap C.q ∧ U C.q s≤τ ((nominal C B).get j).2.2.exec.row ∧
      τ ((nominal C B).get (m i)).2.2.exec.row≤V C.q s

private theorem compare_stamp {C : Data d} {b k : ℕ} (s : Paired C b k) :
    layout s.exec=layout s.stamp.cfg := by rw [s.hStamp,s.hLayout]

private theorem τ_of_layout {p d : ℕ} {a b : Config p d} (h : layout a=layout b) :
    τ a.row=τ b.row := by
  have hr : a.row.radius=b.row.radius := congrArg (Label.r ∘ Layout.row) h
  have hd : a.row.speed=b.row.speed := congrArg (Label.δ ∘ Layout.row) h
  unfold τ
  rw [hr,hd]

set_option maxHeartbeats 450000 in
/-- Original off-tree reference return errors, specifically the
ones read by the calling row, are the fixed indexed comparison
errors. The same coefficient's saved creator supplies its allowed
radius history; it is not taken from the later reference caller. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ} (W : Tracked C P t g₁ g₂ b (k+1))
    (X : E) (j : I C B) (hW : ∀w,ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w=⟨k+1,b,W.run w⟩) :
    Nonempty (ReferenceRows C B g X P t g₁ g₂ W j) := by
  classical
  let n:=CNoise C P t g₁ g₂
  let z:=CRoot C P t g₁ g₂
  let w₀ : Realization d := fun _=>0
  choose m hm using fun i=>VisitGaussianV0704Step52FixedReferenceIndex.fixed C B bank g W X j hW i
  have hM i : rank (m i)=k := by
    have H := rank_actual C B g (n w₀) X (z w₀) (m i)
    rw [hm i w₀] at H
    exact H.symm
  refine ⟨⟨m,hM,?_,?_⟩⟩
  · intro w i
    have h := reference_fields C (W.run w) (selectReference W i w)
    have er : referCfg (W.run w).exec (rowAt W.cfg i).1 =
        some (VisitGaussianV0704Step16PairedTree.reference C (W.run w) (selectReference W i w)).exec := h.1
    have cr : VisitGaussianOffTreeCompareVisit.reference (W.run w).cmp (rowAt W.cfg i).1 =
        some (VisitGaussianV0704Step16PairedTree.reference C (W.run w) (selectReference W i w)).cmp := h.2.1
    simp only [implReturn,execRef,compReturn,er,cr,Option.map_some,Option.getD_some,
      err,ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry,VisitGaussianV0704Step37NativeReturnRecurrence.difference]
    rw [hm i w]
  · intro i
    let p := W.run w₀
    let q := VisitGaussianV0704Step16PairedTree.reference C p (selectReference W i w₀)
    have hRef := (reference_fields C p (selectReference W i w₀)).2.2
    have hEq : ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w₀=⟨k+1,b,p⟩ := hW w₀
    have he : (⟨k+1,b,p⟩ : Entry C)∈forest C B g (n w₀) X (z w₀) := by
      rw [←hEq]
      exact List.get_mem _ _
    have hCert := VisitGaussianV0704Step54ForestCertificate.actual C B g (n w₀) X (z w₀) _ he
    have hc : rowAt W.cfg i∈activeRefs p.exec.row := (selectReference W i w₀).property
    have hc' : rowAt W.cfg i∈activeRefs p.stamp.cfg.row := by
      rw [←VisitGaussianOffTreeLayout.active (compare_stamp p)]
      exact hc
    have hC₀ : (rowAt W.cfg i).2≠0 := by
      exact of_decide_eq_true (List.mem_filter.mp hc').2
    have hO := referenceOrigin hCert.origin hRef (List.mem_of_mem_filter hc') hC₀
    have hp : τ p.stamp.cfg.row=τ ((nominal C B).get j).2.2.exec.row := by
      have hL := at_label C B g (n w₀) X (z w₀) j
      rw [show entryAt C B g (n w₀) X (z w₀) j=⟨k+1,b,p⟩ from hEq] at hL
      exact τ_of_layout ((compare_stamp p).symm.trans hL)
    have hq : τ q.stamp.cfg.row=τ ((nominal C B).get (m i)).2.2.exec.row := by
      have hL := at_label C B g (n w₀) X (z w₀) (m i)
      rw [hm i w₀] at hL
      exact τ_of_layout ((compare_stamp q).symm.trans hL)
    dsimp only at hO
    rw [hp,hq] at hO
    exact ⟨_,hO⟩
end
end ColdStartV13.VisitGaussianV0704Step56IndexedReferenceReturns
#print axioms ColdStartV13.VisitGaussianV0704Step56IndexedReferenceReturns.actual
