import ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
import ColdStartV13.VisitGaussianV0704Step16PairedTree

namespace ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeReferenceMass ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianV0704Step29AncestorRequests
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- The native paired call at every original realization, with a
measured history signature fixed by the literal deterministic addresses. -/
structure Tracked (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) (b k : ℕ) where
  cfg : Config C.p d
  past : List (Slot C.p)
  cursor : Cursor C b k cfg past
  run : Realization d→Paired C b k
  same : ∀w,(run w).cmp=VisitGaussianV0704Step33MeasuredCursor.actual cursor P t g₁ g₂ w

def root (C : Data d) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (i : Clock C.p) :
    Tracked C P t g₁ g₂ 0 (C.k/2-1) :=
  ⟨_,[],VisitGaussianV0704Step33MeasuredCursor.root C X i,
    fun w=>VisitGaussianV0704Step16PairedTree.root C X (CRoot C P t g₁ g₂ w) .physical i,
    fun w=> (root_actual C X P i t g₁ g₂ w).symm⟩

private theorem native_layout {C : Data d} {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b k) (w : Realization d) : layout (U.run w).exec=layout U.cfg := by
  rw [(U.run w).hLayout,U.same w]
  exact U.cursor.family.layout (entry C P t g₁ g₂ U.past w)

def selectReference {C : Data d} {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b (k+1)) (j : Ref U.cfg) (w : Realization d) :
    {a : Addr C.p×ℝ // a∈activeRefs (U.run w).exec.row} :=
  ⟨rowAt U.cfg j,by rw [VisitGaussianOffTreeLayout.active (native_layout U w)];exact List.get_mem _ _⟩

theorem reference (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ} (U : Tracked C P t g₁ g₂ b (k+1))
    (j : Ref U.cfg) :
    ∃ V : Tracked C P t g₁ g₂ (b+1) k,
      (∀w,V.run w=VisitGaussianV0704Step16PairedTree.reference C (U.run w) (selectReference U j w)) ∧
      V.cfg.task=.auxiliary := by
  obtain ⟨cfg,V,_,ht,seen⟩:=VisitGaussianV0704Step33MeasuredCursor.reference C B bank U.cursor j
  let f := fun w=>VisitGaussianV0704Step16PairedTree.reference C (U.run w) (selectReference U j w)
  have hF (w : Realization d) : (f w).cmp=VisitGaussianV0704Step33MeasuredCursor.actual V P t g₁ g₂ w := by
    have h := (reference_fields C (U.run w) (selectReference U j w)).2.1
    change VisitGaussianOffTreeCompareVisit.reference (U.run w).cmp (rowAt U.cfg j).1=some (f w).cmp at h
    rw [U.same w] at h
    exact Option.some.inj (h.symm.trans (seen (entry C P t g₁ g₂ U.past w)))
  exact ⟨⟨cfg,U.past,V,f,hF⟩,fun _=>rfl,ht⟩

private theorem advance_congr {C : Data d} {B : ClockBank d} {n : Noise C.p d}
    (k : ℕ) {s s' : State C.p d} (e : s=s')
    (h : ColdStartV13.VisitGaussianOffTreeSolve.Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (h' : ColdStartV13.VisitGaussianOffTreeSolve.Valid C s'.cfg.row.radius (radiusRatio C s') s'.cfg.row.speed)
    (i : Clock C.p) :
    advance C s h (step C B n k s) i=advance C s' h' (step C B n k s') i := by
  subst s'
  rfl

theorem output (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (g : Vec d→Vec d)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ} (U : Tracked C P t g₁ g₂ b (k+1))
    (i : Clock C.p) (hi : i∈outputClocks C.p U.cfg.task) :
    ∃ V : Tracked C P t g₁ g₂ (b+1) k,
      ∀w,V.run w=VisitGaussianV0704Step16PairedTree.output C B g (CNoise C P t g₁ g₂ w) (U.run w) i := by
  obtain ⟨V,seen⟩:=VisitGaussianV0704Step33MeasuredCursor.output C B bank U.cursor i hi
  let f := fun w=>VisitGaussianV0704Step16PairedTree.output C B g (CNoise C P t g₁ g₂ w) (U.run w) i
  have hF (w : Realization d) : (f w).cmp=VisitGaussianV0704Step33MeasuredCursor.actual V P t g₁ g₂ w := by
    rw [seen P t g₁ g₂ w]
    exact advance_congr k (U.same w) _ _ i
  exact ⟨⟨_,_,V,f,hF⟩,fun _=>rfl⟩

set_option maxHeartbeats 500000 in
/-- Every index of the exact original paired trace has a fixed-history
cursor; by construction it is at the same literal native request path
on every realization. No assertion is made merely for an independent
comparison tree with a matching aggregate law. -/
theorem cover (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (g : Vec d→Vec d)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} (k b : ℕ) (U : Tracked C P t g₁ g₂ b k)
    (w₀ : Realization d) (u : Σ k b : ℕ,Paired C b k)
    (hu : u∈trace C B g (CNoise C P t g₁ g₂ w₀) k b (U.run w₀)) :
    ∃ k' b',∃ V : Tracked C P t g₁ g₂ b' k',
      u=⟨k',b',V.run w₀⟩ ∧ ∀w,⟨k',b',V.run w⟩∈
        trace C B g (CNoise C P t g₁ g₂ w) k b (U.run w) := by
  classical
  induction k generalizing b with
  | zero =>
    have h : u=⟨0,b,U.run w₀⟩ := List.mem_singleton.mp hu
    exact ⟨0,b,U,h,fun _=>List.mem_cons_self⟩
  | succ k ih =>
    rw [trace,List.cons_append] at hu
    rcases List.mem_cons.mp hu with hu|hu
    · refine ⟨k+1,b,U,hu,?_⟩
      intro w
      rw [trace,List.cons_append]
      exact List.mem_cons_self
    rcases List.mem_append.mp hu with hr|ho
    · obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp hr
      have hm : a.val∈activeRefs U.cfg.row := by
        rw [←VisitGaussianOffTreeLayout.active (native_layout U w₀)]
        exact a.property
      obtain ⟨j,haj⟩:=List.mem_iff_get.mp hm
      have he : selectReference U j w₀=a := Subtype.ext haj
      obtain ⟨V,hV,_⟩:=reference C B bank U j
      rw [←he,←hV w₀] at ha
      obtain ⟨k',b',T,e,hT⟩:=ih (b+1) V ha
      refine ⟨k',b',T,e,?_⟩
      intro w
      rw [trace,List.cons_append]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨selectReference U j w,by simp,
        by rw [←hV w];exact hT w⟩
    · obtain ⟨i,hi,hO⟩:=List.mem_flatMap.mp ho
      have ht (w : Realization d) : (U.run w).exec.task=U.cfg.task :=
        congrArg Layout.task (native_layout U w)
      rw [ht w₀] at hi
      obtain ⟨V,hV⟩:=output C B bank g U i hi
      rw [←hV w₀] at hO
      obtain ⟨k',b',T,e,hT⟩:=ih (b+1) V hO
      refine ⟨k',b',T,e,?_⟩
      intro w
      rw [trace,List.cons_append]
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i,by rwa [ht w],by rw [←hV w];exact hT w⟩
end
end ColdStartV13.VisitGaussianV0704Step34CursorTrace
#print axioms ColdStartV13.VisitGaussianV0704Step34CursorTrace.cover
