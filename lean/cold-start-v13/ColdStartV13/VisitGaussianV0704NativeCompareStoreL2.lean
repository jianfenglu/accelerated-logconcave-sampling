import ColdStartV13.VisitGaussianNativeComparisonStep
import ColdStartV13.VisitGaussianV0704Step43RootMoments
import ColdStartV13.VisitGaussianOffTreeOutputIH

namespace ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step43RootMoments
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

def stored {p : ℕ} (s : State p d) (a : Addr p) : E :=
  (s.cfg.scope.getRow a).elim 0 (fun row=>center (withRow s row))


/-- An already saved solved center is not recomputed after the
new suffix is appended. The added force entries have fresh addresses
by the original scope invariant of that preexisting row. -/
theorem stored_old {p : ℕ} (s : State p d) (T : Cube p→Stored p d) (Q : Cube p→E)
    (i : Clock p) (h : Good s.cfg) (a : Addr p) (ha : a.1<s.cfg.scope.length) :
    stored (VisitGaussianOffTreeCompareVisit.output s T Q i) a=stored s a := by
  unfold stored
  change ((s.cfg.scope++[_] : Scope p d).getRow a).elim _ _=_
  rw [Scope.getRow_append_of_inside _ _ _ ha]
  cases hr : s.cfg.scope.getRow a with
  | none => rfl
  | some r =>
    simp only [Option.elim_some]
    unfold center readCorrection
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hin := Scope.getRow_inside ((h.2 _ _ hr).1 j hj)
    change j.2 • appendForces s Q j.1=j.2 • s.forces j.1
    simp only [appendForces,ite_eq_right hin.ne]

theorem stored_new {p : ℕ} (s : State p d) (T : Cube p→Stored p d) (Q : Cube p→E)
    (i : Clock p) (j : Cube p) :
    stored (VisitGaussianOffTreeCompareVisit.output s T Q i) (s.cfg.scope.length,Sum.inr j)=
      center (withRow (VisitGaussianOffTreeCompareVisit.output s T Q i) (T j)) := by
  unfold stored
  change ((s.cfg.scope++[_] : Scope p d).getRow (s.cfg.scope.length,Sum.inr j)).elim _ _=_
  rw [Scope.getRow_append_index]
  rfl

/-- Store the actual solved centers of every accessible row, including
ones which are not visited until a much later auxiliary reference. -/
structure Moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (s : Ω→State p d) : Prop where
  center : MemLp (fun w=>center (s w)) 2 μ
  saved : ∀ a,MemLp (fun w=>stored (s w) a) 2 μ

theorem root {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) (X : E) (Z : Ω→E) (hZ : MemLp Z 2 μ) (i : Clock C.p) :
    Moments μ (fun w=>initial C .physical X (Z w) i) := by
  refine ⟨entering μ C X Z hZ i,?_⟩
  rintro ⟨n,key⟩
  cases n with
  | zero =>
    cases key with
    | inl j =>
      have e : (fun w=>stored (initial C .physical X (Z w) i) (0,Sum.inl j))=
          fun w=>center (initial C .physical X (Z w) j) := funext (fun _=>rfl)
      rw [e]
      exact entering μ C X Z hZ j
    | inr j => exact MemLp.zero'
  | succ n => exact MemLp.zero'

/-- Referencing an older creator uses its already stored solved
center and leaves the full store unchanged. -/
theorem reference {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {s s' : Ω→State p d} (M : Moments μ s)
    (a : Addr p) (h : ∀w,VisitGaussianOffTreeCompareVisit.reference (s w) a=some (s' w)) :
    Moments μ s' := by
  have hs : ∀w,center (s' w)=stored (s w) a ∧ ∀ j,stored (s' w) j=stored (s w) j := by
    intro w
    have e := h w
    unfold VisitGaussianOffTreeCompareVisit.reference referCfg at e
    cases hr : (s w).cfg.scope.getRow a with
    | none => simp only [hr,Option.map_none,reduceCtorEq] at e
    | some q =>
      have eq := Option.some.inj (by simpa only [hr,Option.map_some] using e)
      rw [←eq]
      exact ⟨by simp only [stored,hr,Option.elim_some];rfl,fun j=>rfl⟩
  refine ⟨?_,?_⟩
  · rw [show (fun w=>center (s' w))=(fun w=>stored (s w) a) from funext (fun w=>(hs w).1)]
    exact M.saved a
  · intro j
    rw [show (fun w=>stored (s' w) j)=(fun w=>stored (s w) j) from funext (fun w=>(hs w).2 j)]
    exact M.saved j

private theorem len_layout {p : ℕ} {a b : Config p d} (h : layout a=layout b) :
    a.scope.length=b.scope.length := by
  simpa only [Function.comp_apply,layout,scopeLabels,List.length_map] using congrArg (List.length ∘ Layout.scope) h

end
end ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
#print axioms ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.stored_old
#print axioms ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.root
#print axioms ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.reference
