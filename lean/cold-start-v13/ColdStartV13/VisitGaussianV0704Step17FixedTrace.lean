import ColdStartV13.VisitGaussianV0704Step16PairedTree
import ColdStartV13.VisitGaussianNativeAllCalls

namespace ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianNativeAllCalls ColdStartV13.VisitGaussianV0704Step13NativeError
open ColdStartV13.VisitGaussianV0704Step16PairedTree
noncomputable section
variable {d : ℕ}

abbrev Entry (C : Data d) := Σ k b : ℕ,Paired C b k

def execRead {C : Data d} (v : Entry C) : ℕ×Config C.p d :=
  (v.1,v.2.2.exec)

/-- The proof-instrumented trace projects to exactly the original
executed call list, including terminal ones. This validates a fixed
finite index for the RMS maximum without silently relabeling a
center-dependent branch. -/
theorem trace_exec (C : Data d) (B : ColdStartV13.VisitGaussianOffTreeCompareVisit.ClockBank d)
    (g : Vec d→Vec d) (n : Noise C.p d) (k b : ℕ) (s : Paired C b k) :
    (trace C B g n k b s).map execRead=calls C.q C.L g n k s.exec := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [trace,calls]
    simp only [List.cons_append,List.map_cons,List.map_append,List.map_flatMap,
      execRead,childEntries,List.flatMap_append]
    congr 1
    apply congrArg₂ List.append
    · unfold referenceEntries
      rw [List.flatMap_map]
      have hA : (activeRefs s.exec.row).attach.map Subtype.val=activeRefs s.exec.row :=
        List.attach_map_subtype_val _
      conv_rhs => rw [←hA,List.flatMap_map]
      apply List.flatMap_congr
      intro a _
      have href := (reference_fields C s a).1
      simp only [href,Option.map_some,Option.getD_some]
      exact ih (b+1) (reference C s a)
    · rw [List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      exact ih (b+1) (output C B g n s i)

theorem fixed_trace (C : Data d) (B : ColdStartV13.VisitGaussianOffTreeCompareVisit.ClockBank d)
    (g g' : Vec d→Vec d) (n n' : Noise C.p d) (k b : ℕ) {s s' : Paired C b k}
    (h : layout s.exec=layout s'.exec) :
    ((trace C B g n k b s).map execRead).map (layout ∘ Prod.snd)=
      ((trace C B g' n' k b s').map execRead).map (layout ∘ Prod.snd) := by
  rw [trace_exec,trace_exec,layouts C.q C.L g g' n n' k h,
    layouts C.q C.L g' g' n' n' k (s:=s'.exec) (s':=s'.exec) rfl]

/-- Every one of the fixed addresses has a unique actual numerical
entry, and absolute position and creator depth need not coincide. -/
theorem paths_distinct (C : Data d) (B : ColdStartV13.VisitGaussianOffTreeCompareVisit.ClockBank d)
    (g : Vec d→Vec d) (n : Noise C.p d) (k b : ℕ) (s : Paired C b k) :
    (((trace C B g n k b s).map execRead).map (Config.path ∘ Prod.snd)).Nodup := by
  rw [trace_exec]
  have h := VisitGaussianOffTreeLive.shapes C s.hExec.1
  exact path_nodup C.q C.L g n k s.exec h.1 h.2
end
end ColdStartV13.VisitGaussianV0704Step17FixedTrace
#print axioms ColdStartV13.VisitGaussianV0704Step17FixedTrace.trace_exec
#print axioms ColdStartV13.VisitGaussianV0704Step17FixedTrace.fixed_trace
