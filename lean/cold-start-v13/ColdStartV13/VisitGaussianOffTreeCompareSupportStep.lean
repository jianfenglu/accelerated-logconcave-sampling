import ColdStartV13.VisitGaussianOffTreeCompareVisit

namespace ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeSolve
open WithLp
noncomputable section
variable {d : ℕ}
local notation "cv" => VisitGaussianOffTreeCompareVisit.visit

set_option maxHeartbeats 360000 in
/-- Opaque one-step equality of the true comparison renderer. The
reference and output calls are exactly its genuine child calls. -/
theorem successor (C : Data d) (B : ClockBank d) (n n' : Noise C.p d) (k : ℕ) (s : State C.p d)
    (hg : readGain n s.cfg=readGain n' s.cfg) (hn : n s.cfg.path .shift=n' s.cfg.path .shift)
    (hR : ∀ a : Addr C.p×ℝ,a∈activeRefs s.cfg.row→
      ((reference s a.1).map (cv C B n k))=(reference s a.1).map (cv C B n' k))
    (hs : ∀ (Q : Cube C.p→V (Fin d)) (S G : Vec d) (i : Clock C.p),
      i∈outputClocks C.p s.cfg.task →
      cv C B n k (output s (gridRows C.q C.L s.cfg S G) Q i)=
        cv C B n' k (output s (gridRows C.q C.L s.cfg S G) Q i)) :
    cv C B n (k+1) s=cv C B n' (k+1) s := by
  let read (N : Noise C.p d) (a : Addr C.p) : VisitGaussianOffTreeCompareVisit.Result C.p d :=
    ((reference s a).map (cv C B N k)).getD ⟨0,none,[]⟩
  have hRef (a : Addr C.p × ℝ) (ha : a∈activeRefs s.cfg.row) : read n a.1=read n' a.1 := by
    unfold read
    rw [hR a ha]
  have hVal : ((activeRefs s.cfg.row).map (fun a=>a.2 • (read n a.1).ret)) =
      (activeRefs s.cfg.row).map (fun a=>a.2 • (read n' a.1).ret) :=
    List.map_congr_left (fun a ha=>by rw [hRef a ha])
  have hMarks : ((activeRefs s.cfg.row).flatMap (fun a=>(read n a.1).marks)) =
      (activeRefs s.cfg.row).flatMap (fun a=>(read n' a.1).marks) :=
    List.flatMap_congr (fun a ha=>by rw [hRef a ha])
  dsimp only [read] at hVal hMarks
  by_cases hV : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed
  · simp only [VisitGaussianOffTreeCompareVisit.visit,hg,hn,dite_eq_left hV,hVal,hMarks]
    by_cases hd : s.cfg.task=.decode
    · have hi : (0:Clock C.p)∈outputClocks C.p s.cfg.task := by simp [outputClocks,hd]
      have he (Q : Cube C.p→V (Fin d)) (S G : Vec d) := hs Q S G 0 hi
      simp only [ite_eq_left hd,he]
    · have he (Q : Cube C.p→V (Fin d)) (S G : Vec d) (i : Clock C.p) :=
        hs Q S G i (by simp [outputClocks,hd])
      simp only [ite_eq_right hd,he]
  · simp only [VisitGaussianOffTreeCompareVisit.visit,dite_eq_right hV]

end
end ColdStartV13.VisitGaussianOffTreeCompareSupport
#print axioms ColdStartV13.VisitGaussianOffTreeCompareSupport.successor
