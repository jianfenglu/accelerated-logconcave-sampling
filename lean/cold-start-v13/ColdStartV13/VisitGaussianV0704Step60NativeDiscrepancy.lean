import ColdStartV13.VisitGaussianV0704Step53NativeCreatorEdge
import ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent
import ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray
import ColdStartV13.VisitGaussianV0704Step59PointwiseToL2

open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeReferenceMass (rowAt)
open ColdStartV13.VisitGaussianCreatorDeltaRMS (delta)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step19CreatorDiscrepancy (implReturn compReturn)
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitGaussianV0704Step51StableStamps (Key)
open ColdStartV13.VisitGaussianV0704Step55FixedCreatorParent (anchor key_actual resolve)
open ColdStartV13.VisitGaussianV0704Step57WeightedReturns (bw)
open ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray (Local c)
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct (entry_measurable)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open MeasureTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

abbrev datum (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) : E :=
  let v := ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w
  delta v.2.2.exec v.2.2.cmp.cfg

/-- On every original realization this records only the creator key of
the same saved grid entry. The key is deterministic by the synchronized
native traversal; the creator's state itself is never held fixed. -/
theorem stable (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) :
    (ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w).2.2.stamp.current=
      (anchor C B g X P t g₁ g₂ j).2.2.stamp.current :=
  congrArg Prod.snd (key_actual C B bank g hg X P t g₁ g₂ j w)

theorem measurable (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) :
    AEStronglyMeasurable (datum C B g X P t g₁ g₂ j) (baseMeasure d) := by
  obtain ⟨k,b,V,hV,_,_,he⟩:=VisitGaussianV0704NativeIndexedStamps.actual C B bank g hg X P t g₁ g₂ j
  have hY := hV.1.center.aestronglyMeasurable
  have hX : Measurable (fun w : Realization d=>(toLp 2 (V.run w).cmp.cfg.row.center : E)) := by
    have eq : (fun w : Realization d=>(V.run w).cmp)=
        fun w=>VisitGaussianV0704Step33MeasuredCursor.actual V.cursor P t g₁ g₂ w := funext V.same
    have H := V.cursor.family.y.comp (entry_measurable C P t g₁ g₂ V.past)
    change Measurable ((fun s : State C.p d=>(toLp 2 s.cfg.row.center : E)) ∘
      (fun w : Realization d=>(V.run w).cmp))
    rw [eq]
    exact H
  have hEq : datum C B g X P t g₁ g₂ j=
      fun w=>(toLp 2 (V.run w).exec.row.center : E)-toLp 2 (V.run w).cmp.cfg.row.center := by
    funext w
    have hEntry : ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w=
        ⟨k,b,V.run w⟩ := he w
    exact congrArg (fun u : VisitGaussianV0704Step17FixedTrace.Entry C=>
      delta u.2.2.exec u.2.2.cmp.cfg) hEntry
  rw [hEq]
  exact hY.sub hX.aestronglyMeasurable

theorem root_zero (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B)
    (h : (anchor C B g X P t g₁ g₂ j).2.2.stamp.current=none) :
    datum C B g X P t g₁ g₂ j=0 := by
  funext w
  exact VisitGaussianV0704Step53NativeCreatorEdge.no_birth C B g (CNoise C P t g₁ g₂ w)
    X (CRoot C P t g₁ g₂ w) _ (List.get_mem _ _) ((stable C B bank g hg X P t g₁ g₂ j w).trans h)

set_option maxHeartbeats 440000 in
/-- Signed Eq. (881) on the actual fixed dependent row. The only
substitution for the realized grid anchor is the proved [0,1] upper
bound in Step53. Source references here are exactly the separately
selected fixed indexed reference returns from the actual creator. -/
theorem successor (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) {birth : VisitGaussianNativeCreatorStamp.Birth C.p}
    (h : (anchor C B g X P t g₁ g₂ j).2.2.stamp.current=some birth) :
    ∃ m : I C B,rank j<rank m ∧ bw m≤bw j ∧
      ∀ ref : Local m→I C B,
        (∀ w i,let u:=ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ m w
          let ad:=(rowAt ((nominal C B).get m).2.2.exec i).1
          implReturn C g (CNoise C P t g₁ g₂ w) (rank m-1) u.2.2.exec ad-
          compReturn C B (CNoise C P t g₁ g₂ w) (rank m-1) u.2.2.cmp ad=
          err C B g X P t g₁ g₂ (ref i) w) →
        ∀ w,‖datum C B g X P t g₁ g₂ j w‖≤‖datum C B g X P t g₁ g₂ m w‖+
          ∑ i : Local m,|c m i| * ‖err C B g X P t g₁ g₂ (ref i) w‖ := by
  obtain ⟨m,hm,_,hr,hb⟩:=resolve C B g X P t g₁ g₂ j h
  refine ⟨m,hr,hb,?_⟩
  intro ref hRef w
  let n:=CNoise C P t g₁ g₂ w
  let z:=CRoot C P t g₁ g₂ w
  let u:=entryAt C B g n X z m
  let v:=entryAt C B g n X z j
  have eu : layout u.2.2.exec=layout ((nominal C B).get m).2.2.exec :=
    at_label C B g n X z m
  have hPath : u.2.2.cmp.cfg.path=birth.address := by
    have hu' : u.2.2.exec.path=u.2.2.cmp.cfg.path := congrArg Layout.path u.2.2.hLayout
    have hL' : u.2.2.exec.path=((nominal C B).get m).2.2.exec.path := congrArg Layout.path eu
    exact hu'.symm.trans (hL'.trans hm)
  have hd : v.2.2.stamp.current=some birth :=
    (stable C B bank g hg X P t g₁ g₂ j w).trans h
  have H := VisitGaussianV0704Step53NativeCreatorEdge.actual C B g n X z v u
    (List.get_mem _ _) (List.get_mem _ _) hd hPath
  have hRow := VisitGaussianOffTreeLayout.active eu
  have hRank : u.1=rank m := rank_actual C B g n X z m
  change ‖datum C B g X P t g₁ g₂ j w‖≤‖datum C B g X P t g₁ g₂ m w‖+_ at H
  rw [hRow] at H
  refine H.trans ?_
  refine add_le_add (le_refl _) ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  let ad := (rowAt ((nominal C B).get m).2.2.exec i).1
  let F : ℕ→E := fun k=>implReturn C g n (k-1) u.2.2.exec ad-
    compReturn C B n (k-1) u.2.2.cmp ad
  have e : F (rank m)=err C B g X P t g₁ g₂ (ref i) w := hRef w i
  exact congrArg (fun y : E=>|c m i| * ‖y‖) ((congrArg F hRank).trans e)

end
end ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy
#print axioms ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy.measurable
#print axioms ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy.successor
