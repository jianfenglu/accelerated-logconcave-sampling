import ColdStartV13.VisitGaussianV0704NativeOutputHead

namespace ColdStartV13.VisitGaussianV0704NativeSubtrace
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
noncomputable section
variable {d : ℕ}

def subtrace (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (u : Entry C) : List (Entry C) := trace C B g n u.1 u.2.1 u.2.2

set_option maxHeartbeats 400000 in
/-- The actual descendant subtree itself lies inside the same trace.
This isolates the causal containment from output-index casts. -/
theorem contained (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k b : ℕ) (s : Paired C b k) (u : Entry C) (hu : u∈trace C B g n k b s) :
    ∀ q∈subtrace C B g n u, q∈trace C B g n k b s := by
  induction k generalizing b with
  | zero =>
    rw [trace] at hu
    have e : u=⟨0,b,s⟩ := List.mem_singleton.mp hu
    subst u
    exact fun _ h=>h
  | succ k ih =>
    rw [trace,List.cons_append,List.mem_cons] at hu
    rcases hu with e|hChild
    · subst u
      exact fun _ h=>h
    rcases List.mem_append.mp hChild with hr|ho
    · obtain ⟨a,ha,hu'⟩:=List.mem_flatMap.mp hr
      have hin := ih (b+1) (VisitGaussianV0704Step16PairedTree.reference C s a) hu'
      intro q hq
      have hq' := hin q hq
      rw [trace,List.cons_append]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨a,ha,hq'⟩
    · obtain ⟨i,hi,hu'⟩:=List.mem_flatMap.mp ho
      have hin := ih (b+1) (VisitGaussianV0704Step16PairedTree.output C B g n s i) hu'
      intro q hq
      have hq' := hin q hq
      rw [trace,List.cons_append]
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i,hi,hq'⟩

end
end ColdStartV13.VisitGaussianV0704NativeSubtrace
#print axioms ColdStartV13.VisitGaussianV0704NativeSubtrace.contained
