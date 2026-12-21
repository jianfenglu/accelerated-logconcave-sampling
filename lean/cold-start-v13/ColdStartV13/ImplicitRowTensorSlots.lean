import ColdStartV13.ImplicitRowContractions
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

/-!
# Arbitrary slot splits of one-edge tensor joins
-/

namespace ColdStartV13.ImplicitRowTensorSlots

open Finset ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowContractions

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]

/-- Every tensor entry is indexed by one basis coordinate per slot. -/
abbrev Tensor (A K : Type*) := (A → K) → ℝ

/-- Flatten a tensor across an arbitrary binary assignment of its slots. -/
def flatten (t : Tensor A K) (p : A→Prop)
    (u : Subtype p→K) (v : {a // ¬p a}→K) : ℝ :=
  t (fun a => if h : p a then u ⟨a,h⟩ else v ⟨a,h⟩)

private def splitFor (t : Tensor A K) (p : A→Prop) (c : ℝ) : Prop :=
  @splitBound _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) (flatten t p) c

def allSplits (t : Tensor A K) (c : ℝ) : Prop :=
  ∀ p : A→Prop, (∃ a, p a) → (∃ a, ¬p a) → splitFor t p c

/-- Join on one additional common slot. -/
def tensorJoin (a : Tensor (A ⊕ PUnit.{1}) K) (b : Tensor (B ⊕ PUnit.{1}) K) : Tensor (A ⊕ B) K :=
  fun v => ∑ k, a (Sum.elim (fun i => v (.inl i)) (fun _ => k)) *
    b (Sum.elim (fun j => v (.inr j)) (fun _ => k))

private def splitArrows {A B K : Type*} (p : A⊕B→Prop) :
    (Subtype p→K) ≃ (({a // p (.inl a)}→K) × ({b // p (.inr b)}→K)) :=
  (Equiv.arrowCongr Equiv.subtypeSum (Equiv.refl K)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] private theorem splitArrows_symm_left {A B K : Type*} (p : A⊕B→Prop)
    (u : {a // p (.inl a)}→K) (v : {b // p (.inr b)}→K) (a : A) (ha : p (.inl a)) :
    (splitArrows p).symm (u,v) ⟨.inl a,ha⟩ = u ⟨a,ha⟩ := rfl

@[simp] private theorem splitArrows_symm_right {A B K : Type*} (p : A⊕B→Prop)
    (u : {a // p (.inl a)}→K) (v : {b // p (.inr b)}→K) (b : B) (hb : p (.inr b)) :
    (splitArrows p).symm (u,v) ⟨.inr b,hb⟩ = v ⟨b,hb⟩ := rfl

private def discardFalse (E K : Type*) : ((E→K) × (Subtype (fun _ : PUnit.{1} => False)→K)) ≃ (E→K) where
  toFun := Prod.fst
  invFun f := (f,fun z => False.elim z.property)
  left_inv _ := Prod.ext rfl (funext fun z => False.elim z.property)
  right_inv _ := rfl

private def collapseTrue (E K : Type*) : ((E→K) × (Subtype (fun _ : PUnit.{1} => True)→K)) ≃ ((E→K) × K) where
  toFun uv := (uv.1,uv.2 ⟨PUnit.unit,trivial⟩)
  invFun vk := (vk.1,fun _ => vk.2)
  left_inv v := Prod.ext rfl (funext fun _ => congrArg v.2 (Subtype.ext (Subsingleton.elim _ _)))
  right_inv _ := rfl

private def falseJoinMask (p : A→Prop) : A⊕PUnit.{1}→Prop := Sum.elim p (fun _=>False)
private def trueJoinMask (p : A→Prop) : A⊕PUnit.{1}→Prop := Sum.elim p (fun _=>True)

private def posFalse (p : A→Prop) : (Subtype (falseJoinMask p)→K) ≃ (Subtype p→K) :=
  (splitArrows (falseJoinMask p)).trans (discardFalse _ _)

private def negFalse (p : A→Prop) : ({a // ¬falseJoinMask p a}→K) ≃ (({a // ¬p a}→K)×K) :=
  (splitArrows (fun a => ¬falseJoinMask p a)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.subtypeEquivProp (by simp : (fun _ : PUnit.{1} => ¬False) = fun _=> True)) (Equiv.refl _)) |>.trans
      (collapseTrue _ _))

private def posTrue (p : B→Prop) : (Subtype (trueJoinMask p)→K) ≃ (K×(Subtype p→K)) :=
  (splitArrows (trueJoinMask p)).trans ((collapseTrue _ _).trans (Equiv.prodComm _ _))

private def negTrue (p : B→Prop) : ({a // ¬trueJoinMask p a}→K) ≃ ({b // ¬p b}→K) :=
  (splitArrows (fun a => ¬trueJoinMask p a)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.subtypeEquivProp (by simp : (fun _ : PUnit.{1} => ¬True) = fun _=> False)) (Equiv.refl _)) |>.trans
      (discardFalse _ _))

omit [Fintype A] [Fintype K] in
@[simp] private theorem posFalse_left (p : A→Prop) (u : Subtype p→K) (a : A) (h : p a) :
    (posFalse p).symm u ⟨.inl a,h⟩ = u ⟨a,h⟩ := rfl

omit [Fintype A] [Fintype K] in
@[simp] private theorem negFalse_left (p : A→Prop) (u : {a // ¬p a}→K) (k : K) (a : A) (h : ¬p a) :
    (negFalse p).symm (u,k) ⟨.inl a,h⟩ = u ⟨a,h⟩ := rfl

omit [Fintype A] [Fintype K] in
@[simp] private theorem negFalse_right (p : A→Prop) (u : {a // ¬p a}→K) (k : K) (e : PUnit.{1})
    (h : ¬falseJoinMask p (.inr e)) :
    (negFalse p).symm (u,k) ⟨.inr e,h⟩ = k := rfl

omit [Fintype B] [Fintype K] in
@[simp] private theorem posTrue_left (p : B→Prop) (u : Subtype p→K) (k : K) (b : B) (h : p b) :
    (posTrue p).symm (k,u) ⟨.inl b,h⟩ = u ⟨b,h⟩ := rfl

omit [Fintype B] [Fintype K] in
@[simp] private theorem posTrue_right (p : B→Prop) (u : Subtype p→K) (k : K) (e : PUnit.{1})
    (h : trueJoinMask p (.inr e)) :
    (posTrue p).symm (k,u) ⟨.inr e,h⟩ = k := rfl

omit [Fintype B] [Fintype K] in
@[simp] private theorem negTrue_left (p : B→Prop) (u : {b // ¬p b}→K) (b : B) (h : ¬p b) :
    (negTrue p).symm u ⟨.inl b,h⟩ = u ⟨b,h⟩ := rfl


private theorem splitBound_instanceEq {S T : Type*}
    (s s' : Fintype S) (t t' : Fintype T) (q : S→T→ℝ) (c : ℝ) :
    @splitBound S T s t q c = @splitBound S T s' t' q c := by
  have hs : s = s' := Subsingleton.elim _ _
  have ht : t = t' := Subsingleton.elim _ _
  subst s'; subst t'; rfl

/-- One oriented arbitrary split: the left factor has a free output
and the right factor has a free input. -/
theorem flatten_join_oriented {a : Tensor (A ⊕ PUnit.{1}) K} {b : Tensor (B ⊕ PUnit.{1}) K}
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (ha : allSplits a u) (hb : allSplits b v)
    (p : A⊕B→Prop) (hL : ∃ i, p (.inl i)) (hR : ∃ j, ¬p (.inr j)) :
    splitFor (tensorJoin a b) p (u*v) := by
  let pA : A→Prop := fun i => p (.inl i)
  let pB : B→Prop := fun i => p (.inr i)
  let ma := falseJoinMask pA
  let mb := trueJoinMask pB
  let LA := fun x y => flatten a ma ((posFalse pA).symm x) ((negFalse pA).symm y)
  let LB := fun x y => flatten b mb ((posTrue pB).symm x) ((negTrue pB).symm y)
  have ha0 : splitBound (flatten a (falseJoinMask pA)) u :=
    (splitBound_instanceEq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp
      (ha ma (hL.elim fun i hi => ⟨Sum.inl i,hi⟩) ⟨Sum.inr PUnit.unit,id⟩)
  have ha' : splitBound LA u :=
    splitBound_reindex ha0 (posFalse pA).symm (negFalse pA).symm
  have hb0 : splitBound (flatten b (trueJoinMask pB)) v :=
    (splitBound_instanceEq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp
      (hb mb ⟨Sum.inr PUnit.unit,trivial⟩ (hR.elim fun j hj => ⟨Sum.inl j,hj⟩))
  have hb' : splitBound LB v :=
    splitBound_reindex hb0 (posTrue pB).symm (negTrue pB).symm
  have ht := splitBound_reindex (splitBound_join hu hv ha' hb')
    (splitArrows (K:=K) p) (splitArrows (K:=K) (fun a => ¬p a))
  have he : (fun x y => join LA LB (splitArrows p x) (splitArrows (fun a => ¬p a) y)) =
      flatten (tensorJoin a b) p := by
    funext x y
    unfold join flatten tensorJoin LA LB
    apply sum_congr rfl
    intro k _
    congr 1
    · unfold flatten
      congr 1
      funext t
      rcases t with i | e
      · by_cases h : p (.inl i)
        · simp [ma,pA,falseJoinMask,h,splitArrows]
          rfl
        · simp [ma,pA,falseJoinMask,h,splitArrows]
          rfl
      · simp [ma,falseJoinMask]
        rfl
    · unfold flatten
      congr 1
      funext t
      rcases t with j | e
      · by_cases h : p (.inr j)
        · simp [mb,pB,trueJoinMask,h,splitArrows]
          rfl
        · simp [mb,pB,trueJoinMask,h,splitArrows]
          rfl
      · simp [mb,trueJoinMask]
        rfl
  have hF : splitBound (flatten (tensorJoin a b) p) (u*v) := by rwa [he] at ht
  exact (splitBound_instanceEq inferInstance (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) _ _).mp hF

private theorem splitBound_transpose {I J : Type*} [Fintype I] [Fintype J]
    {q : I→J→ℝ} {c : ℝ} (h : splitBound q c) :
    splitBound (fun j i => q i j) c := by
  intro x y
  have he : (∑ j, x j*action (fun j i => q i j) y j) = ∑ i, y i*action q x i := by
    unfold action
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  convert h y x using 1
  ring

private theorem flatten_neg {a : Tensor A K} {p : A→Prop} {c : ℝ}
    (h : splitBound (flatten a (fun i => ¬p i)) c) : splitBound (flatten a p) c := by
  let e : Subtype p ≃ {i // ¬¬p i} :=
    ⟨fun z => ⟨z.val, not_not_intro z.property⟩, fun z => ⟨z.val, Classical.not_not.mp z.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e' := Equiv.arrowCongr e (Equiv.refl K)
  have h' := splitBound_reindex (splitBound_transpose h) e' (Equiv.refl _)
  have he : (fun u v => flatten a (fun i => ¬p i) ((Equiv.refl _) v) (e' u)) = flatten a p := by
    funext x y
    unfold flatten
    congr 1
    funext i
    by_cases hi : p i <;> simp [hi,e,e']
  rwa [he] at h'


private theorem toSplitFor {a : Tensor A K} {p : A→Prop} {c : ℝ}
    (h : splitBound (flatten a p) c) : splitFor a p c :=
  (splitBound_instanceEq inferInstance (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) _ _).mp h

private theorem splitFor_neg {a : Tensor A K} {p : A→Prop} {c : ℝ}
    (h : splitFor a (fun i=>¬p i) c) : splitFor a p c := by
  have h' : splitBound (flatten a (fun i=>¬p i)) c :=
    (splitBound_instanceEq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp h
  exact toSplitFor (flatten_neg h')

set_option maxHeartbeats 700000 in
/-- Every ordinary split on the joined external slots is bounded by
the factor product, not merely the rooted output/input split. The
orientation is chosen for each split. Both factors retain a free slot. -/
theorem allSplits_tensorJoin [Nonempty A] [Nonempty B]
    {a : Tensor (A ⊕ PUnit.{1}) K} {b : Tensor (B ⊕ PUnit.{1}) K}
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (ha : allSplits a u) (hb : allSplits b v) :
    allSplits (tensorJoin a b) (u*v) := by
  intro p hp hq
  have hh :
      ((∃ i : A, p (Sum.inl i)) ∧ (∃ j : B, ¬p (Sum.inr j))) ∨
      ((∃ i : A, ¬p (Sum.inl i)) ∧ (∃ j : B, p (Sum.inr j))) := by
    rcases hp with ⟨i|j, hx⟩ <;> rcases hq with ⟨i'|j',hy⟩
    · obtain ⟨b⟩ := ‹Nonempty B›
      by_cases hb : p (Sum.inr b)
      · exact Or.inr ⟨⟨i',hy⟩,⟨b,hb⟩⟩
      · exact Or.inl ⟨⟨i,hx⟩,⟨b,hb⟩⟩
    · exact Or.inl ⟨⟨i,hx⟩,⟨j',hy⟩⟩
    · exact Or.inr ⟨⟨i',hy⟩,⟨j,hx⟩⟩
    · obtain ⟨a⟩ := ‹Nonempty A›
      by_cases ha : p (Sum.inl a)
      · exact Or.inl ⟨⟨a,ha⟩,⟨j',hy⟩⟩
      · exact Or.inr ⟨⟨a,ha⟩,⟨j,hx⟩⟩
  rcases hh with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · exact flatten_join_oriented (a := a) (b := b) hu hv ha hb p hL hR
  · have Hr : splitFor (tensorJoin a b) (fun x => ¬p x) (u*v) :=
      flatten_join_oriented (a := a) (b := b) hu hv ha hb (fun x => ¬p x) hL
          (hR.imp fun _ hj => not_not_intro hj)
    exact splitFor_neg (a := tensorJoin a b) (p := p) (c := u*v) Hr

end
end ColdStartV13.ImplicitRowTensorSlots
