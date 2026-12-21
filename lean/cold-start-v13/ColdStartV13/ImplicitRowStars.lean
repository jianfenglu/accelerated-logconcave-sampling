import ColdStartV13.ImplicitRowTestedSlots
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Checked star composition trees for Appendix A

Join a multilinear outer tensor to its list of inner tensors, labeled
by child and by exterior slot. Each step joins exactly one edge. The
ordinary split product and the unique tested factor bound propagate
through the entire composition tree, not only a single contraction.
-/

namespace ColdStartV13.ImplicitRowStars

open Finset ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
universe u

variable {K : Type*} [Fintype K]

private theorem splitBound_instanceEq {S T : Type*}
    (s s' : Fintype S) (t t' : Fintype T) (q : S→T→ℝ) (c : ℝ) :
    @splitBound S T s t q c = @splitBound S T s' t' q c := by
  have hs : s=s' := Subsingleton.elim _ _
  have ht : t=t' := Subsingleton.elim _ _
  subst s'; subst t'; rfl

private def pullMask {S T : Type*} (e : S ≃ T) (p : T→Prop) :
    Subtype (p ∘ e) ≃ Subtype p where
  toFun s := ⟨e s.val,s.property⟩
  invFun t := ⟨e.symm t.val, by simpa only [Function.comp_apply,e.apply_symm_apply] using t.property⟩
  left_inv s := Subtype.ext (e.symm_apply_apply s.val)
  right_inv t := Subtype.ext (e.apply_symm_apply t.val)

theorem allSplits_rename {S T : Type*} [Fintype S] [Fintype T] (e : S ≃ T)
    {t : Tensor S K} {c : ℝ} (ht : allSplits t c) : allSplits (rename e t) c := by
  intro p hp hn
  let eL := Equiv.arrowCongr (pullMask e p).symm (Equiv.refl K)
  let eR := Equiv.arrowCongr (pullMask e (fun i => ¬p i)).symm (Equiv.refl K)
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have h0 := ht (p ∘ e) ⟨e.symm i, by simpa only [Function.comp_apply,e.apply_symm_apply] using hi⟩
    ⟨e.symm j, by simpa only [Function.comp_apply,e.apply_symm_apply] using hj⟩
  have h1 : splitBound (flatten t (p ∘ e)) c :=
    (splitBound_instanceEq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp h0
  have h2 := splitBound_reindex h1 eL eR
  have he : (fun u v => flatten t (p ∘ e) (eL u) (eR v)) = flatten (rename e t) p := by
    funext x y
    unfold flatten rename
    apply congrArg t
    funext z
    by_cases hz : p (e z)
    · simp only [Function.comp_apply, dite_eq_left hz]
      rfl
    · simp only [Function.comp_apply, dite_eq_right hz]
      rfl
  rw [he] at h2
  exact (splitBound_instanceEq inferInstance (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) _ _).mp h2

/-- Transfer anisotropic slot geometry faithfully along a relabeling. -/
def renameGeometry {S T : Type*} (e : S ≃ T) (G : S→(K→ℝ)→ℝ) : T→(K→ℝ)→ℝ :=
  fun i => G (e.symm i)

theorem allTests_rename {S T : Type*} [Fintype S] [Fintype T] (e : S ≃ T)
    {t : Tensor S K} {c : ℝ} {G : S→(K→ℝ)→ℝ} (ht : allTests t G c) :
    allTests (rename e t) (renameGeometry e G) c := by
  intro i w
  have h := testAt_rename_hs e t (e.symm i) w
  rw [e.apply_symm_apply] at h
  rw [h]
  exact ht (e.symm i) w

/-- Accumulate the exterior slots of all contracted children. -/
@[reducible] def ExternalSlots (l : List ℕ) (R : Type u) : Type u :=
  match l with
  | [] => R
  | n::l => ExternalSlots l (R⊕Fin n)

@[instance_reducible] private def externalFintype (l : List ℕ) (R : Type u) [Fintype R] :
    Fintype (ExternalSlots l R) :=
  match l with
  | [] => inferInstanceAs (Fintype R)
  | n::l => externalFintype l (R⊕Fin n)

local instance (l : List ℕ) (R : Type u) [Fintype R] :
    Fintype (ExternalSlots l R) := externalFintype l R

/-- The `j`th child has one edge and its own exterior inputs. -/
abbrev ChildTensors (l : List ℕ) (K : Type*) :=
  ∀ j : Fin l.length, Tensor (Fin (l.get j)⊕PUnit.{1}) K

/-- Relabel the first outer input as the distinguished join edge. -/
def pullHead (R : Type u) (k : ℕ) : R⊕Fin (k+1) ≃ (R⊕Fin k)⊕PUnit.{1} :=
  (Equiv.sumCongr (Equiv.refl R) ((finSuccEquiv k).trans
    (Equiv.optionEquivSumPUnit (Fin k)))).trans (Equiv.sumAssoc R (Fin k) PUnit.{1}).symm

/-- Keep the first child's external slots to the left of the not-yet
contracted outer edges. -/
def afterHead (R : Type u) (n k : ℕ) : (R⊕Fin k)⊕Fin n ≃ (R⊕Fin n)⊕Fin k :=
  (Equiv.sumAssoc R (Fin k) (Fin n)).trans
    ((Equiv.sumCongr (Equiv.refl R) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc R (Fin n) (Fin k)).symm)

/-- The actual recursively ordered contraction of an outer tensor
with its children, along the exact single edge of every child. -/
def star (l : List ℕ) (R : Type u) (t : Tensor (R⊕Fin l.length) K)
    (ch : ChildTensors l K) : Tensor (ExternalSlots l R) K :=
  match l with
  | [] => rename (Equiv.sumEmpty R (Fin 0)) t
  | n::l => star l (R⊕Fin n)
      (rename (afterHead R n l.length)
        (tensorJoin (rename (pullHead R l.length) t) (ch 0)))
      (fun i => ch i.succ)

/-- One step of the anisotropic test budget. Each exposed slot belongs
to just one tensor; the multiplier is the opposite split cap. -/
def edgeGeometry {A B : Type*} (p q : ℝ)
    (G : (A⊕PUnit.{1})→(K→ℝ)→ℝ) (H : (B⊕PUnit.{1})→(K→ℝ)→ℝ) :
    A⊕B → (K→ℝ) → ℝ :=
  Sum.elim (fun i w => q*G (.inl i) w) (fun j w => p*H (.inl j) w)

abbrev ChildGeometry (l : List ℕ) (K : Type*) :=
  ∀ j : Fin l.length, (Fin (l.get j)⊕PUnit.{1}) → (K→ℝ) → ℝ

/-- Explicit exterior slot test allowance after all contractions.
At each edge, its owner keeps the same quadratic test vector and is
charged precisely the opposite split cap. -/
def starGeometry (l : List ℕ) (R : Type u) (p : ℝ) (q : Fin l.length → ℝ)
    (G : (R⊕Fin l.length)→(K→ℝ)→ℝ) (H : ChildGeometry l K) :
    ExternalSlots l R → (K→ℝ) → ℝ :=
  match l with
  | [] => renameGeometry (Equiv.sumEmpty R (Fin 0)) G
  | n::l => starGeometry l (R⊕Fin n) (p*q 0) (fun j=>q j.succ)
      (renameGeometry (afterHead R n l.length)
        (edgeGeometry p (q 0) (renameGeometry (pullHead R l.length) G) (H 0)))
      (fun j=>H j.succ)


private theorem allSplits_inst {R : Type*} (f f' : Fintype R)
    {t : Tensor R K} {c : ℝ} (h : @allSplits R K f _ t c) : @allSplits R K f' _ t c := by
  have he : f = f' := Subsingleton.elim _ _
  subst f'; exact h

private theorem allTests_inst {R : Type*} (f f' : Fintype R)
    {t : Tensor R K} {G : R→(K→ℝ)→ℝ} {c : ℝ} (h : @allTests R K f _ t G c) :
    @allTests R K f' _ t G c := by
  have he : f = f' := Subsingleton.elim _ _
  subst f'; exact h

/-- Actual composition tree split and tested-H transport. Only the
tested tensor contributes its local test budget (and hence its
Hessian); all other factors contribute ordinary split norms. -/
theorem star_controls (l : List ℕ) (R : Type u) [Fintype R] [Nonempty R]
    (hl : ∀ j : Fin l.length, 0 < l.get j)
    {t : Tensor (R⊕Fin l.length) K} {p : ℝ} {G : (R⊕Fin l.length)→(K→ℝ)→ℝ}
    {ch : ChildTensors l K} {q : Fin l.length→ℝ} {H : ChildGeometry l K}
    (hp : 0≤p) (hq : ∀ j,0≤q j) (ht : allSplits t p) (htt : allTests t G 1)
    (hch : ∀ j, allSplits (ch j) (q j)) (hct : ∀ j, allTests (ch j) (H j) 1) :
    allSplits (star l R t ch) (p*∏ j,q j) ∧
      allTests (star l R t ch) (starGeometry l R p q G H) 1 := by
  induction l generalizing R p with
  | nil =>
    constructor
    · rw [show (∏ j : Fin ([] : List ℕ).length, q j) = 1 by simp,mul_one]
      exact allSplits_inst inferInstance (externalFintype [] R)
        (allSplits_rename (Equiv.sumEmpty R (Fin 0)) ht)
    · exact allTests_inst inferInstance (externalFintype [] R)
        (allTests_rename (Equiv.sumEmpty R (Fin 0)) htt)
  | cons n l ih =>
    have hn : 0<n := hl 0
    let hN : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let b0 : Tensor (Fin n⊕PUnit.{1}) K := ch 0
    let g0 : (Fin n⊕PUnit.{1})→(K→ℝ)→ℝ := H 0
    have hs0 : allSplits b0 (q 0) := hch 0
    have ht0 : allTests b0 g0 1 := hct 0
    have hhS := allSplits_rename (pullHead R l.length) ht
    have hhT := allTests_rename (pullHead R l.length) htt
    have hJ := allSplits_tensorJoin hp (hq 0) hhS hs0
    have hT : allTests (tensorJoin (rename (pullHead R l.length) t) b0)
        (edgeGeometry p (q 0) (renameGeometry (pullHead R l.length) G) g0) 1 := by
      simpa only [edgeGeometry,one_mul,mul_one] using allTests_tensorJoin hp (hq 0) hhS hs0 hhT ht0
    have e := ih (R⊕Fin n) (fun j=>hl j.succ) (p := p*q 0) (mul_nonneg hp (hq 0))
      (fun j=>hq j.succ) (allSplits_rename (afterHead R n l.length) hJ)
      (allTests_rename (afterHead R n l.length) hT)
      (fun j=>hch j.succ) (fun j=>hct j.succ)
    rw [show (∏ j : Fin (n::l).length, q j) = q 0 * ∏ j : Fin l.length, q j.succ from
      Fin.prod_univ_succ q]
    constructor
    · refine allSplits_inst (externalFintype l (R⊕Fin n)) (externalFintype (n::l) R) ?_
      simpa only [star,b0,mul_assoc] using e.1
    · refine allTests_inst (externalFintype l (R⊕Fin n)) (externalFintype (n::l) R) ?_
      simpa only [star,starGeometry,b0,g0] using e.2

/-- Where an original outer exterior slot appears after all joins. -/
def rootSlot (l : List ℕ) (R : Type u) : R → ExternalSlots l R :=
  match l with
  | [] => id
  | n::l => fun r => rootSlot l (R⊕Fin n) (.inl r)

/-- Where the `i`th exterior input of a child appears after all joins. -/
def childSlot (l : List ℕ) (R : Type u) (j : Fin l.length) : Fin (l.get j) → ExternalSlots l R :=
  match l with
  | [] => Fin.elim0 j
  | n::l => Fin.cases (fun i => rootSlot l (R⊕Fin n) (.inr i))
      (fun j => childSlot l (R⊕Fin n) j) j

private def edgeWords (l : ℕ) : (Fin (l+1)→K) ≃ K × (Fin l→K) where
  toFun v := (v 0,fun i=>v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by funext i; cases i using Fin.cases <;> simp
  right_inv p := by simp

/-- Exact tensor-network formula: each vector-valued Taylor composition
factor attaches to its prescribed input and every shared basis
coordinate is summed once. -/
theorem star_eq_sum (l : List ℕ) (R : Type u) (t : Tensor (R⊕Fin l.length) K)
    (ch : ChildTensors l K) (z : ExternalSlots l R→K) :
    star l R t ch z =
      ∑ v : Fin l.length→K, t (Sum.elim (z ∘ rootSlot l R) v) *
        ∏ j, ch j (Sum.elim (z ∘ childSlot l R j) (fun _=>v j)) := by
  induction l generalizing R with
  | nil =>
    have hU : (univ : Finset (Fin 0→K)) = {Fin.elim0} := Finset.eq_univ_of_card _
      (by simp)
      |>.symm
    rw [hU,sum_singleton]
    simp only [List.length_nil,Fintype.prod_empty,mul_one]
    unfold star rename
    apply congrArg t
    funext j
    cases j with
    | inl r => rfl
    | inr j => exact Fin.elim0 j
  | cons n l ih =>
    let S : Type u := R⊕Fin n
    let e := edgeWords (K:=K) l.length
    let r := rename (afterHead R n l.length) (tensorJoin (rename (pullHead R l.length) t) (ch 0))
    let C : ChildTensors l K := fun j => ch j.succ
    let zz : ExternalSlots l S→K := z
    change star l S r C zz = _
    rw [ih S r C zz]
    let W := fun v : Fin (l.length+1)→K =>
      t (Sum.elim (z ∘ rootSlot (n::l) R) v) *
      ∏ j, ch j (Sum.elim (z ∘ childSlot (n::l) R j) (fun _=>v j))
    have hw : (∑ v : Fin (l.length+1)→K, W v) =
        ∑ p : K × (Fin l.length→K), W (Fin.cons p.1 p.2) :=
      (e.symm.sum_comp W).symm
    change _ = ∑ v : Fin (l.length+1)→K, W v
    rw [hw,Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro v _
    change r (Sum.elim (z ∘ rootSlot l S) v)*_ =
      ∑ s, t (Sum.elim (z ∘ rootSlot (n::l) R) (Fin.cons s v)) *
        ∏ j, ch j (Sum.elim (z ∘ childSlot (n::l) R j) (fun _ => (Fin.cons (α := fun _ => K) s v) j))
    have hr :
        r (Sum.elim (z ∘ rootSlot l S) v) =
          ∑ s, t (Sum.elim (z ∘ rootSlot (n::l) R) (Fin.cons s v)) *
            ch 0 (Sum.elim (z ∘ childSlot (n::l) R 0) (fun _ => s)) := by
      unfold r rename tensorJoin
      apply sum_congr rfl
      intro s _
      congr 1
      · apply congrArg t
        funext j
        rcases j with x|i
        · rfl
        · cases i using Fin.cases
          · rfl
          · next k => rfl
    rw [hr, sum_mul]
    apply sum_congr rfl
    intro s _
    rw [show (∏ j : Fin (n::l).length,
          ch j (Sum.elim (z ∘ childSlot (n::l) R j) (fun _ => (Fin.cons (α := fun _ => K) s v) j))) =
        ch 0 (Sum.elim (z ∘ childSlot (n::l) R 0) (fun _=>s)) *
          ∏ j : Fin l.length, ch j.succ
            (Sum.elim (z ∘ childSlot l S j) (fun _=>v j)) from
      Fin.prod_univ_succ _]
    rw [mul_assoc]

end
end ColdStartV13.ImplicitRowStars
