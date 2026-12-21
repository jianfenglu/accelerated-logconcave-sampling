import ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs
import ColdStartV13.VisitGaussianV0704Step33MeasuredCursor

namespace ColdStartV13.VisitGaussianV0704Step83DecoderUniformCursor
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeHistoryState (center_measurable GenuineBank)
open ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests (Slot)
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct (entry)
open ColdStartV13.VisitGaussianV0704Step33MeasuredCursor (Cursor actual)
open ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs (history_joint)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- The cursor is selected from entry-independent native layout
before quantifying over P,t, or any elementary realization. This
gives the one joint law required by the unconditioned decoder. -/
theorem uniform (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    (X : E) (i : Clock C.p) (l : List (Clock C.p)) (hl : l.length<C.k/2) :
    ∃ (k : ℕ) (cfg : Config C.p d) (past : List (Slot C.p)) (U : Cursor C l.length k cfg past),
      cfg.task=.physical ∧ k+l.length+1=C.k/2 ∧
        ∀ (P : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Realization d),
          actual U P t g₁ g₂ w=stateAt C B (CNoise C P t g₁ g₂ w)
            X (CRoot C P t g₁ g₂ w) i l := by
  induction l with
  | nil =>
    let U := VisitGaussianV0704Step33MeasuredCursor.root C X i
    refine ⟨C.k/2-1,_,[],U,rfl,?_,fun P t g₁ g₂ w=>?_⟩
    · have h := U.family.ready.2
      change C.k/2-1+0+1=C.k/2
      omega
    · exact VisitGaussianV0704Step33MeasuredCursor.root_actual C X P i t g₁ g₂ w
  | cons j l ih =>
    have hl₀ : l.length<C.k/2 := by simp only [List.length_cons] at hl;omega
    obtain ⟨k,cfg,past,U,hT,hk,hU⟩:=ih hl₀
    have hpos : 0<k := by simp only [List.length_cons] at hl;omega
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hj : j∈VisitNoisePathTrace.outputClocks C.p cfg.task := by
      rw [hT]
      simp only [VisitNoisePathTrace.outputClocks,reduceCtorEq,ite_false,List.mem_finRange]
    obtain ⟨V,hV⟩:=VisitGaussianV0704Step33MeasuredCursor.output C B bank U j hj
    refine ⟨k,_,_,V,hT,?_,?_⟩
    · simp only [List.length_cons]
      omega
    intro P t g₁ g₂ w
    let n:=CNoise C P t g₁ g₂ w
    let z:=CRoot C P t g₁ g₂ w
    let st:=actual U P t g₁ g₂ w
    have hA : stateAt C B n X z i l=st := (hU P t g₁ g₂ w).symm
    have hvalid : VisitGaussianOffTreeSolve.Valid C st.cfg.row.radius (radiusRatio C st) st.cfg.row.speed :=
      valid C (U.family.live (entry C P t g₁ g₂ past w))
    have hK : C.k/2-(l.length+2)=k := by omega
    change actual V P t g₁ g₂ w=stateAt C B n X z i (j::l)
    rw [stateAt,hA,hK,dite_eq_left hvalid]
    exact hV P t g₁ g₂ w

theorem measurable_center (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    (X : E) (i : Clock C.p) (l : List (Clock C.p)) (hl : l.length<C.k/2)
    (t : ℕ) (g₁ g₂ : ℝ) :
    Measurable (fun w : E×Realization d=>center (stateAt C B (CNoise C w.1 t g₁ g₂ w.2)
      X (CRoot C w.1 t g₁ g₂ w.2) i l)) := by
  obtain ⟨k,cfg,past,U,_,_,h⟩:=uniform C B bank X i l hl
  have hC := (center_measurable U.family).comp (history_joint C t g₁ g₂ past)
  have e : (fun w : E×Realization d=>center (stateAt C B (CNoise C w.1 t g₁ g₂ w.2)
      X (CRoot C w.1 t g₁ g₂ w.2) i l))=fun w=>center (actual U w.1 t g₁ g₂ w.2) :=
    funext (fun w=>congrArg center (h w.1 t g₁ g₂ w.2).symm)
  rw [e]
  exact hC

end
end ColdStartV13.VisitGaussianV0704Step83DecoderUniformCursor
#print axioms ColdStartV13.VisitGaussianV0704Step83DecoderUniformCursor.uniform
#print axioms ColdStartV13.VisitGaussianV0704Step83DecoderUniformCursor.measurable_center
