import ColdStartV13.VisitGaussianV0704Step62ActualSavedForce

namespace ColdStartV13.VisitGaussianV0704Step63FiniteActualStore
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianOffTreeLive (Ready)
open ColdStartV13.VisitGaussianV0704Step62ActualSavedForce (used)
noncomputable section
variable {d : ℕ}

/-- Native references retain the entire scope and native output
appends one ordered grid table; only literal original addresses count. -/
theorem scope_len {A K s b : ℕ} {cfg : Config (s*A) d}
    (h : Live A K s d b cfg) : cfg.scope.length≤b+1 := by
  induction h with
  | root task X Z i => exact le_rfl
  | @reference b cfg cfg' _ a hLookup _ ih =>
    unfold referCfg at hLookup
    cases hs : cfg.scope.getRow a with
    | none => simp only [hs,Option.map_none,reduceCtorEq] at hLookup
    | some r =>
      have hr : ({cfg with row:=r,path:=.reference a::cfg.path,task:=.auxiliary} : Config (s*A) d)=cfg' :=
        Option.some.inj (by simpa only [hs,Option.map_some] using hLookup)
      rw [←hr]
      exact ih.trans (Nat.le_succ _)
  | output _ S G i _ ih =>
    change (_++[_]).length≤_
    simp only [List.length_append,List.length_singleton]
    omega

theorem used_outside (C : Data d) {b k : ℕ} {q : State C.p d}
    (h : Ready C b k q.cfg) (a : Addr C.p) (ha : C.k≤a.1) : used q a=0 := by
  have hb : b+1≤C.k := by
    have hr : b+k+1=C.k/2 := h.2
    omega
  have hl : q.cfg.scope.length≤a.1 := (scope_len h.1).trans (hb.trans ha)
  have e : q.cfg.scope.getRow a=none := Scope.getRow_of_outside q.cfg.scope a hl
  simp [used,e]

end
end ColdStartV13.VisitGaussianV0704Step63FiniteActualStore
#print axioms ColdStartV13.VisitGaussianV0704Step63FiniteActualStore.scope_len
#print axioms ColdStartV13.VisitGaussianV0704Step63FiniteActualStore.used_outside
