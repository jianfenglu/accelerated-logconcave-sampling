import ColdStartV13.VisitGaussianOffTreeHistoryState

namespace ColdStartV13.VisitGaussianOffTreeHistoryOutput
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState
open MeasureTheory WithLp
noncomputable section
variable {d p : ℕ}
local notation "E" => V (Fin d)

private def saved (f : Cube p→Stored p d) : Key p → Option (Stored p d) :=
  Sum.elim (fun _=>none) (fun j=>some (f j))

/-- Exact native center lookup at an existing address, the one freshly
appended address block, or an absent address. The branch does not look
at any private subtree coordinate. -/
theorem loaded (s : Config p d) (f : Cube p→Stored p d) (i : Clock p) (a : Addr p) :
    loadCenter (outputCfg s f i) a=
      if a.1<s.scope.length then loadCenter s a
      else if a.1=s.scope.length then a.2.elim (fun _=>0) (fun j=>toLp 2 (f j).center)
      else 0 := by
  rcases a with ⟨n,k⟩
  change ((s.scope ++ [saved f]).getRow (n,k)).elim 0 (fun r=>toLp 2 r.center)=_
  by_cases hn:n<s.scope.length
  · rw [Scope.getRow_append_of_inside s.scope (saved f) (n,k) hn]
    exact (ite_eq_left hn).symm
  · rw [ite_eq_right hn]
    by_cases he:n=s.scope.length
    · rw [ite_eq_left he]
      subst n
      rw [Scope.getRow_append_index]
      cases k <;> rfl
    · rw [ite_eq_right he,Scope.getRow_of_outside]
      · rfl
      · simp only [List.length_append,List.length_singleton]
        omega

private theorem length_eq {a b : Config p d} (h : layout a=layout b) :
    a.scope.length=b.scope.length := by
  have H:=congrArg (List.length ∘ Layout.scope) h
  simpa only [Function.comp_apply,layout,scopeLabels,List.length_map] using H

/-- Measured output lookup uses the same old measured values and the
new measured table entries at the unique deterministic native slot. -/
theorem measured_loaded {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (f : H→Cube C.p→Stored C.p d)
    (hf : ∀ j,Measurable (fun h=>toLp 2 (f h j).center : H→E))
    (i : Clock C.p) (a : Addr C.p) :
    Measurable (fun h=>loadCenter (outputCfg (s h).cfg (f h) i) a) := by
  have he : (fun h=>loadCenter (outputCfg (s h).cfg (f h) i) a)=
      fun h=>if a.1<cfg.scope.length then loadCenter (s h).cfg a
      else if a.1=cfg.scope.length then a.2.elim (fun _=>0) (fun j=>toLp 2 (f h j).center)
      else 0 := by
    funext h
    rw [loaded,length_eq (T.layout h)]
  rw [he]
  by_cases ha : a.1<cfg.scope.length
  · simp only [ite_eq_left ha]
    exact T.loaded a
  · simp only [ite_eq_right ha]
    by_cases he : a.1=cfg.scope.length
    · simp only [ite_eq_left he]
      cases a.2 with
      | inl m => exact measurable_const
      | inr j => exact hf j
    · simp only [ite_eq_right he]
      exact measurable_const

/-- Companion exact force lookup. At the appended slot, the new force
is the selected fitted table coordinate, not a returned child value. -/
theorem measured_forces {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (Q : H→Cube C.p→E)
    (hQ : ∀ j,Measurable (fun h=>Q h j)) (a : Addr C.p) :
    Measurable (fun h=>appendForces (s h) (Q h) a) := by
  have he : (fun h=>appendForces (s h) (Q h) a)=
      fun h=>if a.1=cfg.scope.length then a.2.elim (fun _=>0) (Q h) else (s h).forces a := by
    funext h
    rw [appendForces,length_eq (T.layout h)]
  rw [he]
  by_cases he : a.1=cfg.scope.length
  · simp only [ite_eq_left he]
    cases a.2 with
    | inl m => exact measurable_const
    | inr j => exact hQ j
  · simp only [ite_eq_right he]
    exact T.force a

end
end ColdStartV13.VisitGaussianOffTreeHistoryOutput
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.loaded
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.measured_loaded
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.measured_forces
