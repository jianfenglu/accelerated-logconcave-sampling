import ColdStartV13.VisitGaussianCreatorBlockScale
import ColdStartV13.VisitGaussianCreatorCausalRank

namespace ColdStartV13.VisitGaussianV0704Step15OwnCreatorScale
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitGaussianNativeCreatorStamp ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.VisitGaussianCreatorCausalRank
noncomputable section

def Own {p d : ℕ} (q : ℝ) (stamp : Option (Birth p)) (r : Stored p d) : Prop :=
  ∀ b,stamp=some b → U q b.scale≤τ r

/-- The row's own originating creator bound is distinct from the
coefficient-origin guard: it still holds if every coefficient in the
row happens to be zero. -/
structure Invariant {p d : ℕ} (q : ℝ) (s : State p d) : Prop where
  now : Own q s.current s.cfg.row
  saved : ∀ a r,s.cfg.scope.getRow a=some r → Own q (s.rows[a.1]?.getD none) r

theorem root_invariant {p d : ℕ} (q : ℝ) (t : Task) (X Z : Vec d) (i : Clock p) :
    Invariant q (VisitGaussianNativeCreatorStamp.root t X Z i) := by
  refine ⟨?_,?_⟩
  · simp [Own,VisitGaussianNativeCreatorStamp.root]
  · intro a r h
    have hi : a.1<1 := Scope.getRow_inside (by rw [h];rfl)
    have h0 : a.1=0 := by omega
    simp [Own,VisitGaussianNativeCreatorStamp.root,h0]

theorem output_invariant {p d : ℕ} {q L : ℝ} {s : State p d}
    (h : Invariant q s) (hq : 0<q) (hq' : q≤1/2) (hp : 1≤p) (hL : 2≤L)
    (hr : 0<s.cfg.row.radius) (ht : 0<τ s.cfg.row) (hcap : τ s.cfg.row≤cap q)
    (S G : Vec d) (i : Clock p) : Invariant q (output q L s S G i) := by
  let t:=τ s.cfg.row
  let R₀:=R q t
  let table:=gridRows q L s.cfg S G
  let store : Key p→Option (Stored p d) := Sum.elim (fun _=>none) (fun j=>some (table j))
  have hStep := one_step hq hq' ht hcap
  have hR : 0<R₀ := R_pos hq _
  have hR' : R₀≤1/2 := hStep.2.1
  have hNew : U q t≤V q t := hStep.2.2.2.1.trans hStep.2.2.2.2.1
  have hGrid (j : Cube p) : τ (table j)=V q t := by
    let u:=s.cfg.row.radius*scale p R₀ L j
    have hu : 0<u := mul_pos hr (scale_bounds hR hR' hL j).1
    change u*(V q t/u)=V q t
    field_simp [hu.ne']
  have hCurrent : τ (output q L s S G i).cfg.row=U q t := by
    change (s.cfg.row.radius*scale p R₀ L (outIndex i))*s.cfg.row.speed=U q t
    rw [(out_copy hp i hR hR' L).1,U]
    unfold R₀ t τ
    ring
  refine ⟨?_,?_⟩
  · intro b hb
    change some (introduce s)=some b at hb
    have he := Option.some.inj hb
    subst b
    exact hCurrent.ge
  · intro a r ha
    change (s.cfg.scope++[store] : Scope p d).getRow a=some r at ha
    by_cases hi : a.1<s.cfg.scope.length
    · rw [Scope.getRow_append_of_inside _ _ _ hi] at ha
      change Own q (((s.rows++[some (introduce s)])[a.1]?).getD none) r
      rw [List.getElem?_append_left (by simpa only [s.size] using hi)]
      exact h.saved a r ha
    · have hrange : a.1<(s.cfg.scope++[store] : Scope p d).length :=
        Scope.getRow_inside (by rw [ha];rfl)
      have he : a.1=s.cfg.scope.length := by simp at hrange;omega
      rcases a with ⟨n,key⟩
      change n=s.cfg.scope.length at he
      subst n
      rw [Scope.getRow_append_index] at ha
      cases key with
      | inl j => change none=some r at ha;cases ha
      | inr j =>
        have hs : r=table j := (Option.some.inj ha).symm
        subst r
        change Own q (((s.rows++[some (introduce s)])[s.cfg.scope.length]?).getD none) (table j)
        rw [←s.size,List.getElem?_append_right le_rfl,Nat.sub_self]
        intro b hb
        change some (introduce s)=some b at hb
        have he := Option.some.inj hb
        subst b
        exact hNew.trans_eq (hGrid j).symm

theorem reference_invariant {p d : ℕ} {q : ℝ} {s s' : State p d} {a : Addr p}
    (h : Invariant q s) (ha : reference s a=some s') : Invariant q s' := by
  have hstamp := ref_inherits ha
  unfold reference at ha
  cases hR : s.cfg.scope.getRow a with
  | none => simp [hR] at ha
  | some r =>
    have hC : s'.cfg.row=r ∧ s'.cfg.scope=s.cfg.scope := by
      have hs : s' = ⟨{s.cfg with row:=r,path:=.reference a::s.cfg.path,task:=.auxiliary},
        s.rows,s.rows[a.1]?.getD none,s.size⟩ :=
        (Option.some.inj (by simpa only [hR,Option.map_some] using ha)).symm
      rw [hs]
      exact ⟨rfl,rfl⟩
    refine ⟨?_,?_⟩
    · rw [hstamp.2,hC.1]
      exact h.saved a r hR
    · intro a r hr
      rw [hC.2] at hr
      rw [hstamp.1]
      exact h.saved a r hr

theorem original_parent_weight {p d : ℕ} {q : ℝ} (hq : 0<q) (hq' : q≤1/2)
    {s : State p d} (sane : Invariant q s) (causal : Causal s)
    {b : Birth p} (hb : s.current=some b) (H : ℕ) (hH : s.cfg.path.length≤H)
    (ht : 0<b.scale) (hc : b.scale≤cap q) :
    VisitErrorWeights.outputs q (H-b.address.length) b.scale≤
      VisitErrorWeights.outputs q (H-s.cfg.path.length) (τ s.cfg.row) :=
  parent_weight hq hq' ht hc (sane.now b hb) (causal.1 b hb) H hH

end
end ColdStartV13.VisitGaussianV0704Step15OwnCreatorScale
#print axioms ColdStartV13.VisitGaussianV0704Step15OwnCreatorScale.original_parent_weight
