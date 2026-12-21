import ColdStartV13.VisitGaussianV0704Step20WeightedIndex
import ColdStartV13.VisitGaussianV0704Step18CreatorLedger

namespace ColdStartV13.VisitGaussianV0704Step21OriginalAncestry
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step18CreatorLedger ColdStartV13.VisitGaussianV0704Step20WeightedIndex
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem current_mem (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k b : ℕ) (s : Paired C b k) :
    (⟨k,b,s⟩ : Entry C)∈trace C B g n k b s := by
  cases k <;> exact List.mem_cons_self

/-- Resolve every creator stamp inside the actual finite trace. The
old log is included only to permit true recursion through a reference:
when starting the physical root the log is empty, so every resulting
creator is an actual earlier call of this same native execution. -/
theorem lineage (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k b : ℕ) (s : Paired C b k) (past : Log C) (h : Ledger C B g n s past)
    (v : Entry C) (hv : v∈trace C B g n k b s) :
    ∃ p : Log C,Ledger C B g n v.2.2 p ∧
      ∀ u∈p,u∈past ∨ u∈trace C B g n k b s := by
  induction k generalizing b past with
  | zero =>
    have e : v=(⟨0,b,s⟩ : Entry C) := List.mem_singleton.mp hv
    subst v
    exact ⟨past,h,fun u hu=>Or.inl hu⟩
  | succ k ih =>
    let x : Entry C:=⟨k+1,b,s⟩
    let rest := (activeRefs s.exec.row).attach.flatMap
      (fun a=>trace C B g n k (b+1) (VisitGaussianV0704Step16PairedTree.reference C s a))
    let out := (VisitNoisePathTrace.outputClocks C.p s.exec.task).flatMap
      (fun i=>trace C B g n k (b+1) (VisitGaussianV0704Step16PairedTree.output C B g n s i))
    change v∈x::(rest++out) at hv
    rcases List.mem_cons.mp hv with hX|hV
    · subst v
      exact ⟨past,h,fun u hu=>Or.inl hu⟩
    · rcases List.mem_append.mp hV with hR|hOut
      · obtain ⟨a,ha,hTrace⟩:=List.mem_flatMap.mp hR
        obtain ⟨p,hs,H⟩ := ih (b+1) (VisitGaussianV0704Step16PairedTree.reference C s a)
          (x::past) (VisitGaussianV0704Step18CreatorLedger.reference C B g n s past h a) hTrace
        refine ⟨p,hs,?_⟩
        intro u hu
        rcases H u hu with hu|hu
        · rcases List.mem_cons.mp hu with rfl|hu
          · exact Or.inr (current_mem C B g n _ _ s)
          · exact Or.inl hu
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,hu⟩)))
      · obtain ⟨j,hj,hTrace⟩:=List.mem_flatMap.mp hOut
        obtain ⟨p,hs,H⟩:=ih (b+1) (VisitGaussianV0704Step16PairedTree.output C B g n s j)
          (x::past) (VisitGaussianV0704Step18CreatorLedger.output C B g n s past h j) hTrace
        refine ⟨p,hs,?_⟩
        intro u hu
        rcases H u hu with hu|hu
        · rcases List.mem_cons.mp hu with rfl|hu
          · exact Or.inr (current_mem C B g n _ _ s)
          · exact Or.inl hu
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,hj,hu⟩)))

theorem forest_ledger (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v : Entry C) (hv : v∈forest C B g n X Z) :
    ∃ p : Log C,Ledger C B g n v.2.2 p ∧ ∀ u∈p,u∈forest C B g n X Z := by
  obtain ⟨i,hi,hV⟩:=List.mem_flatMap.mp hv
  obtain ⟨p,hP,H⟩:=lineage C B g n (C.k/2-1) 0
    (VisitGaussianV0704Step16PairedTree.root C X Z .physical i) []
    (VisitGaussianV0704Step18CreatorLedger.root C B g n X Z .physical i) v hV
  refine ⟨p,hP,?_⟩
  intro u hu
  exact List.mem_flatMap.mpr ⟨i,hi,(H u hu).resolve_left (by simp)⟩

/-- The stamped parent of a non-root row is a genuine call in the
fixed native forest. It is not synthesized by looking at numerical
equality of rows, and is not that row's last reference caller. -/
theorem parent_present (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v : Entry C) (hv : v∈forest C B g n X Z)
    {stamp : VisitGaussianNativeCreatorStamp.Birth C.p}
    (hStamp : v.2.2.stamp.current=some stamp) :
    ∃ u∈forest C B g n X Z,u.2.2.cmp.cfg.path=stamp.address ∧
      u.2.2.cmp.cfg.row.radius*u.2.2.cmp.cfg.row.speed=stamp.scale := by
  obtain ⟨p,hp,hMem⟩:=forest_ledger C B g n X Z v hv
  have h := hp.current
  rw [hStamp] at h
  obtain ⟨u,hu,ha,hτ,_⟩:=h
  exact ⟨u,hMem u hu,ha,hτ⟩

end
end ColdStartV13.VisitGaussianV0704Step21OriginalAncestry
#print axioms ColdStartV13.VisitGaussianV0704Step21OriginalAncestry.parent_present
