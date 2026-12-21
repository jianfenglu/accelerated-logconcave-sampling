import ColdStartV13.VisitGaussianV0704Step17FixedTrace
import ColdStartV13.VisitGaussianCreatorDeltaRMS

namespace ColdStartV13.VisitGaussianV0704Step18CreatorLedger
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step13NativeError ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianCreatorDeltaRMS
open ColdStartV13.VisitGaussianOffTreeLayout
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Stamp" => VisitGaussianNativeCreatorStamp.State

/-- The actual creator snapshot for a saved row. Pairing happens at the
original creator visit, not at a later reference lookup. -/
abbrev Log (C : Data d) := List (Σ k b : ℕ,Paired C b k)

def mate (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (u : Σ k b : ℕ,Paired C b k) (j : Cube C.p) : Stored C.p d × Stored C.p d :=
  let s:=u.2.2
  let v:=step C B n (u.1 - 1) s.cmp
  (gridRows C.q C.L s.exec (execShift C g n (u.1 - 1) s.exec) (readGain n s.exec) j,
   gridRows C.q C.L s.cmp.cfg (ofLp v.S) (ofLp v.G) j)

/-- Output copies change only speed; references keep the formal centers
of exactly one addressed grid pair. Initial creator has Δ=0. -/
def CameFrom (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (past : Log C) (mark : Option (VisitGaussianNativeCreatorStamp.Birth C.p))
    (e c : Stored C.p d) : Prop :=
  match mark with
  | none => e.center=c.center
  | some a => ∃ u∈past, u.2.2.cmp.cfg.path=a.address ∧
      u.2.2.cmp.cfg.row.radius*u.2.2.cmp.cfg.row.speed=a.scale ∧
      ∃ j, e.center=(mate C B g n u j).1.center ∧ c.center=(mate C B g n u j).2.center

structure Ledger (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b k : ℕ} (s : Paired C b k) (past : Log C) : Prop where
  current : CameFrom C B g n past s.stamp.current s.exec.row s.cmp.cfg.row
  stored : ∀ a e c,s.exec.scope.getRow a=some e → s.cmp.cfg.scope.getRow a=some c →
    CameFrom C B g n past (s.stamp.rows[a.1]?.getD none) e c

private theorem keep {C : Data d} {B : ClockBank d} {g : Vec d→Vec d} {n : Noise C.p d}
    {s : Log C} {mark : Option (VisitGaussianNativeCreatorStamp.Birth C.p)}
    {e c : Stored C.p d} (u : Σ k b : ℕ,Paired C b k)
    (h : CameFrom C B g n s mark e c) : CameFrom C B g n (u::s) mark e c := by
  cases mark with
  | none => exact h
  | some a =>
    obtain ⟨x,hx,h⟩:=h
    exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

theorem root (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (task : Task) (i : Clock C.p) :
    Ledger C B g n (VisitGaussianV0704Step16PairedTree.root C X Z task i) [] := by
  refine ⟨rfl,?_⟩
  intro a e c he hc
  have h : e=c:=Option.some.inj (he.symm.trans hc)
  subst c
  cases a with
  | mk j key =>
    cases j with
    | zero => rfl
    | succ j => rfl

theorem output (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b k : ℕ} (s : Paired C b (k+1)) (past : Log C) (h : Ledger C B g n s past) (i : Clock C.p) :
    Ledger C B g n (VisitGaussianV0704Step16PairedTree.output C B g n s i) (⟨k+1,b,s⟩::past) := by
  let u : Σ k b : ℕ,Paired C b k:=⟨k+1,b,s⟩
  let v:=step C B n k s.cmp
  let ETable : Key C.p→Option (Stored C.p d) := Sum.elim (fun _=>none)
    (fun j=>some (gridRows C.q C.L s.exec (execShift C g n k s.exec) (readGain n s.exec) j))
  let CTable : Key C.p→Option (Stored C.p d) := Sum.elim (fun _=>none)
    (fun j=>some (gridRows C.q C.L s.cmp.cfg (ofLp v.S) (ofLp v.G) j))
  have hLen : s.exec.scope.length=s.cmp.cfg.scope.length := by
    have hL := congrArg (List.length ∘ Layout.scope) s.hLayout
    simpa only [Function.comp_apply,layout,scopeLabels,List.length_map] using hL
  have hstamp : s.stamp.rows.length=s.cmp.cfg.scope.length :=
    s.stamp.size.trans (congrArg (fun c : Config C.p d=>c.scope.length) s.hStamp)
  refine ⟨?_,?_⟩
  · exact ⟨u,List.mem_cons_self,congrArg Config.path s.hStamp.symm,
      congrArg (fun c : Config C.p d=>c.row.radius*c.row.speed) s.hStamp.symm,
      outIndex i,rfl,rfl⟩
  · intro a e c he hc
    change (s.exec.scope++[ETable] : Scope C.p d).getRow a=some e at he
    change (s.cmp.cfg.scope++[CTable] : Scope C.p d).getRow a=some c at hc
    change CameFrom C B g n (u::past)
      (((s.stamp.rows++[some (VisitGaussianNativeCreatorStamp.introduce s.stamp)])[a.1]?).getD none) e c
    by_cases ha:a.1<s.exec.scope.length
    · rw [Scope.getRow_append_of_inside _ _ _ ha] at he
      rw [Scope.getRow_append_of_inside _ _ _ (hLen ▸ ha)] at hc
      rw [List.getElem?_append_left (by rw [hstamp,←hLen];exact ha)]
      exact keep u (h.stored a e c he hc)
    · have hEnd : a.1<(s.exec.scope++[ETable] : Scope C.p d).length :=
        Scope.getRow_inside (by rw [he];rfl)
      have hEq : a.1=s.exec.scope.length := by simp at hEnd;omega
      rcases a with ⟨n₀,key⟩
      change n₀=s.exec.scope.length at hEq
      rw [hEq,Scope.getRow_append_index] at he
      rw [hEq,hLen,Scope.getRow_append_index] at hc
      rw [hEq,hLen,←hstamp,List.getElem?_append_right le_rfl,Nat.sub_self]
      cases key with
      | inl j => change none=some e at he;cases he
      | inr j =>
        exact ⟨u,List.mem_cons_self,congrArg Config.path s.hStamp.symm,
          congrArg (fun c : Config C.p d=>c.row.radius*c.row.speed) s.hStamp.symm,
          j,congrArg Stored.center (Option.some.inj he).symm,
          congrArg Stored.center (Option.some.inj hc).symm⟩

theorem reference (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b k : ℕ} (s : Paired C b (k+1)) (past : Log C) (h : Ledger C B g n s past)
    (a : {a : Addr C.p×ℝ // a∈activeRefs s.exec.row}) :
    Ledger C B g n (VisitGaussianV0704Step16PairedTree.reference C s a) (⟨k+1,b,s⟩::past) := by
  let r:=VisitGaussianV0704Step16PairedTree.reference C s a
  let u : Σ k b : ℕ,Paired C b k := ⟨k+1,b,s⟩
  obtain ⟨he,hc,hs⟩:=reference_fields C s a
  have hstamp := VisitGaussianNativeCreatorStamp.ref_inherits hs
  have hE : r.exec.scope=s.exec.scope ∧ s.exec.scope.getRow a.val.1=some r.exec.row := by
    unfold referCfg at he
    cases hh : s.exec.scope.getRow a.val.1 with
    | none => simp [hh] at he
    | some x =>
      have hx:=Option.some.inj (by simpa only [hh,Option.map_some] using he)
      exact ⟨(congrArg Config.scope hx).symm,congrArg some (congrArg Config.row hx)⟩
  have hC : r.cmp.cfg.scope=s.cmp.cfg.scope ∧ s.cmp.cfg.scope.getRow a.val.1=some r.cmp.cfg.row := by
    unfold VisitGaussianOffTreeCompareVisit.reference referCfg at hc
    cases hh : s.cmp.cfg.scope.getRow a.val.1 with
    | none => simp [hh] at hc
    | some x =>
      have hx:=Option.some.inj (by simpa only [hh,Option.map_some] using hc)
      exact ⟨(congrArg (Config.scope ∘ State.cfg) hx).symm,
        congrArg some (congrArg (Config.row ∘ State.cfg) hx)⟩
  refine ⟨?_,?_⟩
  · rw [hstamp.2]
    exact keep u (h.stored a.val.1 _ _ hE.2 hC.2)
  · intro j e c he hc
    rw [hE.1] at he
    rw [hC.1] at hc
    rw [hstamp.1]
    exact keep u (h.stored j e c he hc)

end
end ColdStartV13.VisitGaussianV0704Step18CreatorLedger
#print axioms ColdStartV13.VisitGaussianV0704Step18CreatorLedger.output
#print axioms ColdStartV13.VisitGaussianV0704Step18CreatorLedger.reference
