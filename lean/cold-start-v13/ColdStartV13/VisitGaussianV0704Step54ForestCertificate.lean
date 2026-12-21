import ColdStartV13.VisitGaussianV0704Step23StampedBudget
import ColdStartV13.VisitGaussianV0704Step20WeightedIndex

namespace ColdStartV13.VisitGaussianV0704Step54ForestCertificate
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex ColdStartV13.VisitGaussianV0704Step23StampedBudget
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitArrayConditioning WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- All actual original creator certificates propagate along nonlocal
reference calls as well as genuine outputs. This reuses the scalar
single-edge proofs and never supplies a substituted coefficient row. -/
theorem trace (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k b : ℕ) (s : Paired C b k) (H : Certificate C s.stamp)
    (v : Entry C) (hv : v∈VisitGaussianV0704Step16PairedTree.trace C B g n k b s) :
    Certificate C v.2.2.stamp := by
  induction k generalizing b with
  | zero =>
    rw [VisitGaussianV0704Step16PairedTree.trace] at hv
    have he : v=⟨0,b,s⟩ := List.mem_singleton.mp hv
    subst v
    exact H
  | succ k ih =>
    rw [VisitGaussianV0704Step16PairedTree.trace,List.cons_append,List.mem_cons] at hv
    rcases hv with hv|hv
    · subst v
      exact H
    rcases List.mem_append.mp hv with hr|ho
    · obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp hr
      have hR := (reference_fields C s a).2.2
      exact ih (b+1) _
        (VisitGaussianV0704Step23StampedBudget.reference C H hR) ha
    · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ho
      let x := step C B n k s.cmp
      have good : Ready C b (k+1) s.stamp.cfg := s.hStamp.symm ▸ s.hCmp
      have h := VisitGaussianV0704Step23StampedBudget.output C H good (ofLp x.S) (ofLp x.G) i
      exact ih (b+1) _ h hi

theorem actual (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (v : Entry C) (hv : v∈forest C B g n X Z) :
    Certificate C v.2.2.stamp := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
  exact trace C B g n _ _ _ (VisitGaussianV0704Step23StampedBudget.root C (ofLp X) (ofLp Z) .physical i) _ hi

end
end ColdStartV13.VisitGaussianV0704Step54ForestCertificate
#print axioms ColdStartV13.VisitGaussianV0704Step54ForestCertificate.actual
