import ColdStartV13.VisitGaussianNativeCreatorStamp
import ColdStartV13.VisitErrorWeights

namespace ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitGaussianNativeCreatorStamp ColdStartV13.VisitErrorWeights
noncomputable section

def τ {p d : ℕ} (r : Stored p d) : ℝ := r.radius*r.speed

/-- Initially the formal origin scale is 1. Every later key refers to
the origin of the actual table at that native address. -/
def tableScale {p d : ℕ} (s : State p d) (i : ℕ) : ℝ :=
  ((((s.rows[i]?).getD none).map Birth.scale).getD 1)

def guard {p d : ℕ} (q : ℝ) (s : State p d) (r : Stored p d) : Prop :=
  ∀ a∈r.refs, a.2≠0 → U q (tableScale s a.1.1)≤τ r

structure Invariant {p d : ℕ} (q : ℝ) (s : State p d) : Prop where
  current : guard q s s.cfg.row
  stored : ∀ a r,s.cfg.scope.getRow a=some r →
    0<tableScale s a.1 ∧ tableScale s a.1≤cap q ∧
    τ r≤V q (tableScale s a.1) ∧ guard q s r

theorem stamp_old {p d : ℕ} (q L : ℝ) (s : State p d) (S G : Vec d)
    (i : Clock p) {a : ℕ} (ha : a<s.cfg.scope.length) :
    tableScale (output q L s S G i) a=tableScale s a := by
  unfold tableScale
  rw [show (output q L s S G i).rows=s.rows++[some (introduce s)] from rfl,
    List.getElem?_append_left (by simpa only [s.size] using ha)]

theorem stamp_new {p d : ℕ} (q L : ℝ) (s : State p d) (S G : Vec d) (i : Clock p) :
    tableScale (output q L s S G i) s.cfg.scope.length=τ s.cfg.row := by
  unfold tableScale
  rw [show (output q L s S G i).rows=s.rows++[some (introduce s)] from rfl,
    ←s.size,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem rootRow {p d : ℕ} {q : ℝ} (hq : 0<q) (hq₁ : q≤1/2)
    (X Z : Vec d) (t : Task) (i j : Clock p)
    (hJ : InScope q 0 (initialStored X Z j).radius (initialStored X Z j).speed) :
    guard q (root t X Z i) (initialStored X Z j) ∧ τ (initialStored X Z j)≤V q 1 := by
  have hV := (one_step hq hq₁ zero_lt_one (cap_ge_one hq hq₁)).2.2.2.2.1
  have hR := hJ.bounds hq hq₁
  have hδ : (initialStored X Z j).speed=1/2 := rfl
  constructor
  · intro a ha _
    obtain ⟨k,_,rfl⟩:=List.mem_map.mp ha
    change U q 1≤τ (initialStored X Z j)
    rw [U,R_small q (by norm_num : (1:ℝ)≤1),one_mul,τ,hδ]
    have hr : 1/2≤(initialStored X Z j).radius := by simpa only [pow_zero] using hR.2.2.2.2
    nlinarith only [hr,hq,hq₁]
  · rw [τ,hδ]
    exact (show (initialStored X Z j).radius*(1/2:ℝ)≤1 by linarith [hR.2.1]).trans hV

theorem rootInvariant {p d : ℕ} {q : ℝ} (hq : 0<q) (hq₁ : q≤1/2)
    (X Z : Vec d) (t : Task) (i : Clock p)
    (hJ : ∀ j : Clock p, InScope q 0 (initialStored X Z j).radius (initialStored X Z j).speed) :
    Invariant q (root t X Z i) := by
  refine ⟨(rootRow hq hq₁ X Z t i i (hJ i)).1,?_⟩
  rintro ⟨k,key⟩ r h
  have hk : k<1 := Scope.getRow_inside (by rw [h]; rfl)
  have he : k=0 := by omega
  subst k
  cases key with
  | inl j =>
    have er : initialStored X Z j=r := Option.some.inj h
    subst r
    exact ⟨zero_lt_one,cap_ge_one hq hq₁,(rootRow hq hq₁ X Z t i j (hJ j)).2,
      (rootRow hq hq₁ X Z t i j (hJ j)).1⟩
  | inr j => change none=some r at h; cases h

/-- For a new reference row old coefficients can survive because V(t)≥t.
For an ordinary output t'=U(t), all old coefficients vanish exactly.
This is where using the creator stamp instead of the last reference
position matters. -/
theorem newGuard {p d : ℕ} {q L : ℝ} {s : State p d} (h : Invariant q s)
    (good : Good s.cfg) (S G : Vec d) (i : Clock p) (j : Cube p)
    (row : Stored p d) (hrefs : row.refs=(gridRows q L s.cfg S G j).refs)
    (hnew : U q (τ s.cfg.row)≤τ row)
    (hold : tAt p (R q (τ s.cfg.row)) j/VisitShift.endpoint (R q (τ s.cfg.row))≠1 →
      τ s.cfg.row≤τ row) :
    guard q (output q L s S G i) row := by
  intro a ha ha₀
  rw [hrefs] at ha
  simp only [gridRows,List.mem_append,List.mem_map] at ha
  rcases ha with ⟨a',ha',rfl⟩ | ⟨v,_,rfl⟩
  · rw [stamp_old _ _ _ _ _ _ (Scope.getRow_inside (good.1.1 a' ha'))]
    have h1 : a'.2≠0 := fun e=>ha₀ (mul_eq_zero.mpr (Or.inr e))
    refine (h.current a' ha' h1).trans (hold ?_)
    intro e
    exact ha₀ (mul_eq_zero.mpr (Or.inl (sub_eq_zero.mpr e.symm)))
  · rw [stamp_new]
    exact hnew

theorem outputInvariant {p d : ℕ} {q L : ℝ} {s : State p d}
    (h : Invariant q s) (good : Good s.cfg)
    (hq : 0<q) (hq₁ : q≤1/2) (hp : 1≤p) (hL : 2≤L)
    (hr0 : 0<s.cfg.row.radius) (ht : 0<τ s.cfg.row) (htc : τ s.cfg.row≤cap q)
    (S G : Vec d) (i : Clock p) : Invariant q (output q L s S G i) := by
  let t:=τ s.cfg.row
  let ρ:=R q t
  let T:=gridRows q L s.cfg S G
  let saved : Key p→Option (Stored p d) := Sum.elim (fun _=>none) (fun j=>some (T j))
  have hs := one_step hq hq₁ ht htc
  have hρ : 0<ρ := R_pos hq _
  have hρ' : ρ≤1/2 := hs.2.1
  have hτ (j : Cube p) : τ (T j)=V q t := by
    have hb := (scale_bounds hρ hρ' hL j).1
    have hrad : 0<s.cfg.row.radius*scale p ρ L j := mul_pos hr0 hb
    change (s.cfg.row.radius*scale p ρ L j)*(V q t/(s.cfg.row.radius*scale p ρ L j))=V q t
    field_simp [hrad.ne']
  have hcurrent : τ (output q L s S G i).cfg.row=U q t := by
    change (s.cfg.row.radius*scale p ρ L (outIndex i))*s.cfg.row.speed=U q t
    rw [(out_copy hp i hρ hρ' L).1,U]
    unfold ρ t τ
    ring
  refine ⟨newGuard h good S G i (outIndex i) _ rfl hcurrent.ge ?_,?_⟩
  · intro hne
    have endpoint_pos : 0<VisitShift.endpoint ρ :=
      Real.sqrt_pos.2 (by nlinarith [sq_nonneg ρ])
    exact False.elim (hne (by rw [(out_coords hp i ρ L).1,div_self endpoint_pos.ne']))
  · intro a r hr
    change (s.cfg.scope++[saved] : Scope p d).getRow a=some r at hr
    by_cases ha : a.1<s.cfg.scope.length
    · rw [Scope.getRow_append_of_inside _ _ _ ha] at hr
      obtain ⟨h0,h1,h2,h3⟩:=h.stored a r hr
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [stamp_old _ _ _ _ _ _ ha] using h0
      · simpa only [stamp_old _ _ _ _ _ _ ha] using h1
      · simpa only [stamp_old _ _ _ _ _ _ ha] using h2
      · intro b hb hb₀
        rw [stamp_old _ _ _ _ _ _ (Scope.getRow_inside ((good.2 _ _ hr).1 b hb))]
        exact h3 b hb hb₀
    · have hi : a.1<(s.cfg.scope++[saved] : Scope p d).length :=
        Scope.getRow_inside (by rw [hr]; rfl)
      have he : a.1=s.cfg.scope.length := by simp at hi;omega
      rcases a with ⟨ax,key⟩
      change ax=s.cfg.scope.length at he
      subst ax
      rw [Scope.getRow_append_index] at hr
      cases key with
      | inl j => change none=some r at hr;cases hr
      | inr j =>
        have er : T j=r:=Option.some.inj hr
        subst r
        rw [stamp_new]
        refine ⟨ht,htc,(hτ j).le,newGuard h good S G i j _ rfl ?_ ?_⟩
        · rw [hτ j]
          exact hs.2.2.2.1.trans hs.2.2.2.2.1
        · intro _
          rw [hτ j]
          exact hs.2.2.2.2.1

theorem referenceInvariant {p d : ℕ} {q : ℝ} {s s' : State p d} {a : Addr p}
    (h : Invariant q s) (ha : reference s a=some s') : Invariant q s' := by
  have hstamp := (ref_inherits ha).1
  have hrows : ∀ i,tableScale s' i=tableScale s i := by intro i; unfold tableScale; rw [hstamp]
  unfold reference at ha
  cases hr : s.cfg.scope.getRow a with
  | none => simp [hr] at ha
  | some r =>
    have hs : s' = ⟨{s.cfg with row:=r,path:=.reference a::s.cfg.path,task:=.auxiliary},
        s.rows,s.rows[a.1]?.getD none,s.size⟩ :=
      (Option.some.inj (by simpa only [hr,Option.map_some] using ha)).symm
    refine ⟨?_,?_⟩
    · rw [show s'.cfg.row=r from congrArg (Config.row ∘ State.cfg) hs]
      intro b hb hb₀
      rw [hrows]
      exact (h.stored a r hr).2.2.2 b hb hb₀
    · intro b r' hb
      have hscope : s'.cfg.scope=s.cfg.scope := by rw [hs]
      rw [hscope] at hb
      obtain ⟨g0,g1,g2,g3⟩:=h.stored b r' hb
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [hrows] using g0
      · simpa only [hrows] using g1
      · simpa only [hrows] using g2
      · intro c hc hc₀
        rw [hrows]
        exact g3 c hc hc₀

/-- Exact creator-origin facts consumed by the manuscript's q⁻¹⁶
reference-weight bound. A table lookup supplies the referenced scale;
the originating table stamp supplies the upper and lower scales. -/
theorem referenceOrigin {p d : ℕ} {q : ℝ} {s s' : State p d} {a : Addr p} {c : ℝ}
    (inv : Invariant q s) (href : reference s a=some s')
    (ha : (a,c)∈s.cfg.row.refs) (hc : c≠0) :
    let t:=tableScale s a.1
    0<t ∧ t≤cap q ∧ U q t≤τ s.cfg.row ∧ τ s'.cfg.row≤V q t := by
  unfold reference at href
  cases hr : s.cfg.scope.getRow a with
  | none => simp [hr] at href
  | some r =>
    have hs : s' = ⟨{s.cfg with row:=r,path:=.reference a::s.cfg.path,task:=.auxiliary},
        s.rows,s.rows[a.1]?.getD none,s.size⟩ :=
      (Option.some.inj (by simpa only [hr,Option.map_some] using href)).symm
    have he : s'.cfg.row=r := by rw [hs]
    rw [he]
    exact ⟨(inv.stored a r hr).1,(inv.stored a r hr).2.1,
      inv.current (a,c) ha hc,(inv.stored a r hr).2.2.1⟩
end
end ColdStartV13.VisitGaussianCreatorBlockScale
#print axioms ColdStartV13.VisitGaussianCreatorBlockScale.outputInvariant
#print axioms ColdStartV13.VisitGaussianCreatorBlockScale.referenceOrigin
