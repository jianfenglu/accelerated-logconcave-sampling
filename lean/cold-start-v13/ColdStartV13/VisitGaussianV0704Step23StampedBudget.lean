import ColdStartV13.VisitGaussianV0704Step15OwnCreatorScale
import ColdStartV13.VisitGaussianV0704Step22ScheduledCoefficient
import ColdStartV13.VisitGaussianCreatorCausalRank

namespace ColdStartV13.VisitGaussianV0704Step23StampedBudget
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianNativeCreatorStamp ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.VisitGaussianCreatorCoefficientBudget ColdStartV13.VisitGaussianCreatorCausalRank
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitStorageBridge ColdStartV13.VisitValidity
open ColdStartV13.VisitGaussianV0704Step15OwnCreatorScale
open ColdStartV13.Precision ColdStartV13.VisitScales
noncomputable section
variable {d : ℕ}

abbrev Coeff {p d : ℕ} (q : ℝ) (s : State p d) :=
  VisitGaussianCreatorCoefficientBudget.Invariant q s
abbrev Origin {p d : ℕ} (q : ℝ) (s : State p d) :=
  VisitGaussianCreatorBlockScale.Invariant q s

private theorem coeff_root {p d : ℕ} {q : ℝ} (hq : 0<q) (hq' : q≤1/2) (hp : 1≤p)
    (X Z : Vec d) (t : Task) (i : Clock p) :
    Coeff q (VisitGaussianNativeCreatorStamp.root t X Z i) := by
  refine ⟨root_price hq hq' hp X Z t i i,?_⟩
  rintro ⟨n,key⟩ r hr
  have hn : n=0 := by
    have h : n<1 := Scope.getRow_inside (by rw [hr];rfl)
    omega
  subst n
  cases key with
  | inl j =>
    have he : r=initialStored X Z j := (Option.some.inj hr).symm
    subst r
    exact root_price hq hq' hp X Z t i j
  | inr j => change none=some r at hr;cases hr

private theorem coeff_output (C : Data d) {b k : ℕ} {s : State C.p d}
    (h : Coeff C.q s) (live : Ready C b (k+1) s.cfg)
    (X Z : Vec d) (i : Clock C.p) :
    Coeff C.q (VisitGaussianNativeCreatorStamp.output C.q C.L s X Z i) := by
  have hA : 90≤C.A:=by have := C.hA;omega
  have P := VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  obtain ⟨hq,hq'⟩:=P.q_range
  have hGF := live.1.ready P (by omega)
  have hV := valid C live
  let table:=gridRows C.q C.L s.cfg X Z
  let block : Key C.p→Option (Stored C.p d):=Sum.elim (fun _=>none) (fun j=>some (table j))
  have hPrice := original_local P (by omega : 18≤C.A) s.cfg hGF.current
  refine ⟨extended h hGF.good hq hV.ratio_hi X Z i (outIndex i) _ rfl (hPrice (outIndex i)),?_⟩
  intro a r hr
  change (s.cfg.scope++[block] : Scope C.p d).getRow a=some r at hr
  by_cases hi:a.1<s.cfg.scope.length
  · rw [Scope.getRow_append_of_inside _ _ _ hi] at hr
    intro x hx
    have hx' : x.1.1<s.cfg.scope.length :=
      Scope.getRow_inside ((hGF.good.2 a r hr).1 x hx)
    rw [stamp_old C.q C.L s X Z i hx']
    exact h.stored a r hr x hx
  · have hu : a.1<(s.cfg.scope++[block] : Scope C.p d).length :=
      Scope.getRow_inside (by rw [hr];rfl)
    have he : a.1=s.cfg.scope.length := by simp at hu;omega
    rcases a with ⟨n,key⟩
    change n=s.cfg.scope.length at he
    subst n
    rw [Scope.getRow_append_index] at hr
    cases key with
    | inl j => change none=some r at hr;cases hr
    | inr j =>
      have he : r=table j := (Option.some.inj hr).symm
      subst r
      exact extended h hGF.good hq hV.ratio_hi X Z i j _ rfl (hPrice j)

private theorem coeff_reference {p d : ℕ} {q : ℝ} {s s' : State p d} {a : Addr p}
    (h : Coeff q s) (ha : reference s a=some s') : Coeff q s' := by
  have hs := (ref_inherits ha).1
  have hScale i : tableScale s' i=tableScale s i := by unfold tableScale;rw [hs]
  unfold VisitGaussianNativeCreatorStamp.reference at ha
  cases hRow : s.cfg.scope.getRow a with
  | none => simp [hRow] at ha
  | some r =>
    have hE : s'=⟨{s.cfg with row:=r,path:=.reference a::s.cfg.path,task:=.auxiliary},
      s.rows,s.rows[a.1]?.getD none,s.size⟩ :=
      (Option.some.inj (by simpa only [hRow,Option.map_some] using ha)).symm
    have hr : s'.cfg.row=r := by rw [hE]
    have hscope : s'.cfg.scope=s.cfg.scope := by rw [hE]
    refine ⟨?_,?_⟩
    · rw [hr]
      intro j hj
      rw [hScale]
      exact h.stored a r hRow j hj
    · intro j r' h'
      rw [hscope] at h'
      intro a' ha'
      rw [hScale]
      exact h.stored j r' h' a' ha'

/-- One combined exact source invariant. Own-row weight, every
active coefficient's creator scale, absolute coefficients and strict
creator ancestry are all independent pieces; none substitutes for
any of the others. -/
structure Certificate (C : Data d) (s : State C.p d) : Prop where
  origin : Origin C.q s
  coeff : Coeff C.q s
  own : VisitGaussianV0704Step15OwnCreatorScale.Invariant C.q s
  causal : Causal s

theorem root (C : Data d) (X Z : Vec d) (t : Task) (i : Clock C.p) :
    Certificate C (VisitGaussianNativeCreatorStamp.root t X Z i) := by
  have hA : 90≤C.A:=by have := C.hA;omega
  let P := VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  obtain ⟨hq,hq'⟩:=P.q_range
  exact ⟨rootInvariant hq hq' X Z t i (fun j=>(root_ready P X Z j).shape),
    coeff_root hq hq' C.p1 X Z t i,root_invariant C.q t X Z i,root_causal t X Z i⟩

theorem output (C : Data d) {b k : ℕ} {s : State C.p d}
    (h : Certificate C s) (live : Ready C b (k+1) s.cfg) (X Z : Vec d) (i : Clock C.p) :
    Certificate C (VisitGaussianNativeCreatorStamp.output C.q C.L s X Z i) := by
  have hA : 90≤C.A:=by have := C.hA;omega
  let P := VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  obtain ⟨hq,hq'⟩:=P.q_range
  have hG := (shapes C live.1).1
  have ⟨hr,_,hδ,hτ,_⟩ := ((live.1.ready P (by omega)).current.shape.bounds hq hq')
  have ht : 0<τ s.cfg.row := mul_pos hr (by linarith)
  exact ⟨outputInvariant h.origin hG hq hq' C.p1 C.frame.L_floor hr ht hτ X Z i,
    coeff_output C h.coeff live X Z i,
    output_invariant h.own hq hq' C.p1 C.frame.L_floor hr ht hτ X Z i,
    output_causal C.q C.L h.causal X Z i⟩

theorem reference (C : Data d) {s s' : State C.p d} {a : Addr C.p}
    (h : Certificate C s) (ha : VisitGaussianNativeCreatorStamp.reference s a=some s') :
    Certificate C s' :=
  ⟨referenceInvariant h.origin ha,coeff_reference h.coeff ha,
    reference_invariant h.own ha,reference_causal h.causal ha⟩

end
end ColdStartV13.VisitGaussianV0704Step23StampedBudget
#print axioms ColdStartV13.VisitGaussianV0704Step23StampedBudget.root
#print axioms ColdStartV13.VisitGaussianV0704Step23StampedBudget.output
#print axioms ColdStartV13.VisitGaussianV0704Step23StampedBudget.reference
