import ColdStartV13.VisitGaussianV0704Step42ExecutedMoments
import ColdStartV13.VisitGaussianV0704Step45CursorClockMoments
import ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
import ColdStartV13.VisitGaussianV0704Step34CursorTrace

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  ColdStartV13.VisitGaussianV0704Step34CursorTrace.advance_congr
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step42ExecutedMoments.Children
  from ColdStartV13.VisitGaussianV0704Step42ExecutedMoments
namespace ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState (loadCenter)
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianV0704Step13NativeError ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2 (Moments)
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Both actual traversals' center-memory fields are square
integrable on the same fixed-input source realization. No return
error or terminal accuracy assumption is embedded in this invariant. -/
def Good {C : Data d} {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b k) : Prop :=
  VisitGaussianV0704Step41ExecutedFormalL2.Family (baseMeasure d) U.cfg (fun w=>(U.run w).exec) ∧
    Moments (baseMeasure d) (fun w=>(U.run w).cmp)

private theorem all_noise (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    ∀ a r,MemLp (fun w=>(toLp 2 (CNoise C P t g₁ g₂ w a r) : E)) 2 (baseMeasure d) := by
  intro a r
  cases r with
  | physical =>
    exact ((VisitGaussianV0704Step26PhysicalInputMoments.cache C P t g₁ g₂).2.2 a).1
  | auxiliary =>
    have h := vector_standard_withLp (d:=d) (p:=C.p) (.physicalVisit t a .auxiliary)
    exact h.memLp IsGaussian.memLp_two_id
  | shift =>
    have h := vector_standard_withLp (d:=d) (p:=C.p) (.physicalVisit t a .shift)
    exact h.memLp IsGaussian.memLp_two_id

/-- Actual root moments with the original conditioned cache draw.
The two roots share Z; they need not share formal/solved centers. -/
theorem root (C : Data d) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (i : Clock C.p) :
    Good (VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i) := by
  let Z := CRoot C P t g₁ g₂
  have hZ : MemLp Z 2 (baseMeasure d) := (VisitGaussianV0704Step26PhysicalInputMoments.cache C P t g₁ g₂).1
  have h (i : Clock C.p) :
      MemLp (fun w=>(toLp 2 (initialStored (ofLp X) (ofLp (Z w)) i).center : E)) 2 (baseMeasure d) := by
    let c := Quadrature.node ((2^C.p)^2) i/2
    have he : (fun w=>(toLp 2 (initialStored (ofLp X) (ofLp (Z w)) i).center : E))=
        fun w=>X+c • Z w := by
      funext w
      ext k
      rfl
    rw [he]
    exact (memLp_const X).add (hZ.const_smul c)
  refine ⟨⟨ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
    (VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i),h i,?_⟩,
    VisitGaussianV0704Step46ComparisonStateL2.root (baseMeasure d) C X Z hZ i⟩
  rintro ⟨n,key⟩
  cases n with
  | zero =>
    cases key with
    | inl j => exact h j
    | inr j => exact MemLp.zero'
  | succ n => exact MemLp.zero'

theorem reference (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b (k+1)) (h : Good U) (j : Ref U.cfg) :
    ∃ V : Tracked C P t g₁ g₂ (b+1) k,
      Good V ∧ ∀w,V.run w=VisitGaussianV0704Step16PairedTree.reference C (U.run w) (selectReference U j w) := by
  obtain ⟨V,hV,_⟩:=VisitGaussianV0704Step34CursorTrace.reference C B bank U j
  let a := (rowAt U.cfg j).1
  have hExec (w : Realization d) : referCfg (U.run w).exec a=some (V.run w).exec := by
    rw [hV w]
    exact (reference_fields C (U.run w) (selectReference U j w)).1
  have hCmp (w : Realization d) :
      VisitGaussianOffTreeCompareVisit.reference (U.run w).cmp a=some (V.run w).cmp := by
    rw [hV w]
    exact (reference_fields C (U.run w) (selectReference U j w)).2.1
  have hCfg : ∃ cfg',referCfg U.cfg a=some cfg' := by
    let w : Realization d := fun _=>0
    have he := VisitGaussianOffTreeLayout.reference (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout U w) a
    rw [hExec w,Option.map_some] at he
    cases hf : referCfg U.cfg a with
    | none => simp only [hf,Option.map_none,reduceCtorEq] at he
    | some cfg' => exact ⟨cfg',rfl⟩
  obtain ⟨cfg',hc⟩:=hCfg
  obtain ⟨s,F,hs⟩:=VisitGaussianV0704Step41ExecutedFormalL2.reference h.1 a hc
  have e : s=(fun w=>(V.run w).exec) :=
    funext (fun w=>Option.some.inj ((hs w).symm.trans (hExec w)))
  rw [e] at F
  exact ⟨V,⟨⟨ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V,F.center,F.stored⟩,VisitGaussianV0704Step46ComparisonStateL2.reference h.2 a hCmp⟩,hV⟩

set_option maxHeartbeats 460000 in
theorem output (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b (k+1)) (h : Good U) (ht : U.cfg.task≠.decode)
    (i : Clock C.p) (hi : i∈outputClocks C.p U.cfg.task) :
    ∃ V : Tracked C P t g₁ g₂ (b+1) k,
      Good V ∧ ∀w,V.run w=VisitGaussianV0704Step16PairedTree.output C B g
        (CNoise C P t g₁ g₂ w) (U.run w) i := by
  obtain ⟨V,hV⟩:=VisitGaussianV0704Step34CursorTrace.output C B bank g U i hi
  let μ := baseMeasure d
  let n := CNoise C P t g₁ g₂
  have F := (VisitGaussianV0704Step42ExecutedMoments.finite μ C g n hg (all_noise C P t g₁ g₂)
    (k+1) h.1).2 i
  have e : (fun w=>execOut C g (n w) k (U.run w).exec i)=(fun w=>(V.run w).exec) := by
    funext w
    rw [hV w]
    rfl
  rw [e] at F
  let s := fun w=>VisitGaussianV0704Step33MeasuredCursor.actual U.cursor P t g₁ g₂ w
  let v := fun w=>step C B (n w) k (s w)
  have hEq : (fun w=>(U.run w).cmp)=s := funext U.same
  have hM := h.2
  rw [hEq] at hM
  have hW := VisitGaussianV0704Step45CursorClockMoments.actual C B bank U.cursor ht P t g₁ g₂
  let entry := ColdStartV13.VisitGaussianV0704Step31HistoryProduct.entry C P t g₁ g₂ U.past
  have hEntry : Measurable entry :=
    VisitGaussianV0704Step31HistoryProduct.entry_measurable C P t g₁ g₂ U.past
  let Fm : ColdStartV13.VisitGaussianOffTreeHistoryState.Family C b (k+1) U.cfg s :=
    ⟨U.cursor.family.ready,(fun w=>U.cursor.family.live (entry w)),
      (fun w=>U.cursor.family.layout (entry w)), U.cursor.family.y.comp hEntry,
      (fun j=>(U.cursor.family.loaded j).comp hEntry),
      (fun j=>(U.cursor.family.force j).comp hEntry)⟩
  have hOut := VisitGaussianV0704Step46ComparisonStateL2.output μ C Fm hM v
    hW.1 hW.2.2.1 (fun _=>rfl) i
  have eq : (fun w=>advance C (s w) (valid C (Fm.live w)) (v w) i)=(fun w=>(V.run w).cmp) := by
    funext w
    rw [hV w]
    exact ColdStartV13.VisitGaussianV0704Step34CursorTrace.advance_congr
      (C:=C) (B:=B) (n:=n w) k (U.same w).symm _ _ i
  rw [eq] at hOut
  exact ⟨V,⟨⟨ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V,F.center,F.stored⟩,hOut⟩,hV⟩

end
end ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches
#print axioms ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches.root
#print axioms ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches.output
