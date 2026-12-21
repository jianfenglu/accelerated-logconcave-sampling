import ColdStartV13.ImplicitRowStars

/-!
# Composition-star geometry with affine-leaf testing

When the tested leaf is linear, the exterior test is transported
through its actual matrix to the adjacent force. For all other leaves
test on their own factor. Both rules are carried through the entire
ordered tree, so terms can be bounded against the correct local
force Hessian rather than a surrogate top-order uniform norm.
-/

namespace ColdStartV13.ImplicitRowAffineStars

open Finset ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars
open private ColdStartV13.ImplicitRowStars.externalFintype from ColdStartV13.ImplicitRowStars

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u
local instance (l : List ℕ) (R : Type u) [Fintype R] :
    Fintype (ExternalSlots l R) := ColdStartV13.ImplicitRowStars.externalFintype l R

variable {K : Type*} [Fintype K]

/-- Actual action on slot test vectors of a two-slot linear tensor.
The first slot is the exterior input and the second the shared edge. -/
def affinePush {B : Type*} (_e : B ≃ PUnit.{1}) (b : Tensor (B⊕PUnit.{1}) K)
    (w : K→ℝ) (s : K) : ℝ :=
  ∑ k, w k * b (Sum.elim (fun _=>k) (fun _=>s))

private theorem rename_join_right {A B C : Type*} (e : B ≃ C)
    (a : Tensor (A⊕PUnit.{1}) K) (b : Tensor (B⊕PUnit.{1}) K) :
    rename (Equiv.sumCongr (Equiv.refl A) e) (tensorJoin a b) =
      tensorJoin a (rename (Equiv.sumCongr e (Equiv.refl PUnit.{1})) b) := by
  funext z
  unfold rename tensorJoin
  apply sum_congr rfl
  intro s _
  congr 1
  apply congrArg b
  funext j
  cases j <;> rfl

/-- For a single exterior input, test after the join equals the test
at the root edge by the leaf matrix applied to the vector. This
allows the local root Hessian to see that actual pushed vector. -/
theorem affine_test_transport {A B : Type*} [Fintype A] [Fintype B]
    (e : B ≃ PUnit.{1}) (a : Tensor (A⊕PUnit.{1}) K) (b : Tensor (B⊕PUnit.{1}) K)
    (j : B) (w : K→ℝ) :
    hsNorm (testAt (tensorJoin a b) (.inr j) w) =
      hsNorm (testAt a (.inr PUnit.unit) (affinePush e b w)) := by
  have h := testAt_rename_hs (Equiv.sumCongr (Equiv.refl A) e) (tensorJoin a b) (.inr j) w
  rw [rename_join_right] at h
  have he : e j = PUnit.unit := Subsingleton.elim _ _
  change hsNorm (testAt (tensorJoin a (rename (Equiv.sumCongr e (Equiv.refl PUnit.{1})) b))
      (.inr (e j)) w) = _ at h
  rw [he,test_right_single_transfer] at h
  refine h.symm.trans ?_
  apply congrArg (fun v => hsNorm (testAt a (.inr PUnit.unit) v))
  funext s
  unfold affinePush
  apply sum_congr rfl
  intro k _
  apply congrArg (w k * ·)
  unfold rename
  congr 1
  funext slot
  cases slot <;> rfl

/-- A declared affine leaf may expose its tested input through the
right factor, but no tested estimate on that leaf itself is used. -/
theorem allTests_affineJoin {A B : Type*} [Fintype A] [Fintype B]
    (e : B ≃ PUnit.{1}) (a : Tensor (A⊕PUnit.{1}) K) (b : Tensor (B⊕PUnit.{1}) K)
    (G : (A⊕PUnit.{1})→(K→ℝ)→ℝ) {q : ℝ} (hq : 0≤q)
    (hb : allSplits b q) (hT : allTests a G 1) :
    allTests (tensorJoin a b)
      (Sum.elim (fun i w=>q*G (.inl i) w) (fun _ w=>G (.inr PUnit.unit) (affinePush e b w))) 1 := by
  let hN : Nonempty B := ⟨e.symm PUnit.unit⟩
  intro s w
  cases s with
  | inl i =>
    rw [Sum.elim_inl,one_mul]
    have ht0 := hT (.inl i) w
    rw [one_mul] at ht0
    exact (testAt_tensorJoin_left_hs_bound a hq hb i w).trans
      (mul_le_mul_of_nonneg_left ht0 hq)
  | inr j =>
    rw [Sum.elim_inr]
    exact (le_of_eq (affine_test_transport e a b j w)).trans
      (hT (.inr PUnit.unit) (affinePush e b w))

/-- When present, the equivalence certifies that the child is a
one-input linear map whose test must move to the local force. -/
abbrev AffineFlags (l : List ℕ) := ∀ j : Fin l.length, Option (Fin (l.get j) ≃ PUnit.{1})

/-- Mixed direct/affine test budget for a single join. -/
def mixedGeometry {A B : Type*} (p q : ℝ) (b : Tensor (B⊕PUnit.{1}) K)
    (flag : Option (B ≃ PUnit.{1})) (G : (A⊕PUnit.{1})→(K→ℝ)→ℝ)
    (H : (B⊕PUnit.{1})→(K→ℝ)→ℝ) : A⊕B→(K→ℝ)→ℝ :=
  match flag with
  | none => edgeGeometry p q G H
  | some e => Sum.elim (fun i w=>q*G (.inl i) w) (fun _ w=>G (.inr PUnit.unit) (affinePush e b w))

/-- Full tested geometry after direct- or affine-leaf tests are
propagated through every edge of the ordered composition tree. -/
def mixedStarGeometry (l : List ℕ) (R : Type u) (p : ℝ) (q : Fin l.length → ℝ)
    (ch : ChildTensors l K) (flags : AffineFlags l)
    (G : (R⊕Fin l.length)→(K→ℝ)→ℝ) (H : ChildGeometry l K) :
    ExternalSlots l R → (K→ℝ) → ℝ :=
  match l with
  | [] => renameGeometry (Equiv.sumEmpty R (Fin 0)) G
  | n::l => mixedStarGeometry l (R⊕Fin n) (p*q 0) (fun j=>q j.succ)
      (fun j=>ch j.succ) (fun j=>flags j.succ)
      (renameGeometry (afterHead R n l.length)
        (mixedGeometry p (q 0) (ch 0) (flags 0) (renameGeometry (pullHead R l.length) G) (H 0)))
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

/-- Full mixed tested-star transport. A leaf marked affine contributes
only its ordinary split norm and its actual matrix action on the input
vector; its own tested inequality is not a premise. -/
theorem mixed_star_controls (l : List ℕ) (R : Type u) [Fintype R] [Nonempty R]
    (hl : ∀ j : Fin l.length, 0 < l.get j)
    {t : Tensor (R⊕Fin l.length) K} {p : ℝ} {G : (R⊕Fin l.length)→(K→ℝ)→ℝ}
    {ch : ChildTensors l K} {q : Fin l.length→ℝ} {H : ChildGeometry l K}
    (flags : AffineFlags l)
    (hp : 0≤p) (hq : ∀ j,0≤q j) (ht : allSplits t p) (htt : allTests t G 1)
    (hch : ∀ j, allSplits (ch j) (q j))
    (hct : ∀ j, flags j = none → allTests (ch j) (H j) 1) :
    allSplits (star l R t ch) (p*∏ j,q j) ∧
      allTests (star l R t ch) (mixedStarGeometry l R p q ch flags G H) 1 := by
  induction l generalizing R p with
  | nil =>
    constructor
    · rw [show (∏ j : Fin ([] : List ℕ).length, q j) = 1 by simp,mul_one]
      exact allSplits_inst inferInstance (ColdStartV13.ImplicitRowStars.externalFintype [] R)
        (allSplits_rename (Equiv.sumEmpty R (Fin 0)) ht)
    · exact allTests_inst inferInstance (ColdStartV13.ImplicitRowStars.externalFintype [] R)
        (allTests_rename (Equiv.sumEmpty R (Fin 0)) htt)
  | cons n l ih =>
    have hn : 0<n := hl 0
    let hN : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let b0 : Tensor (Fin n⊕PUnit.{1}) K := ch 0
    let g0 : (Fin n⊕PUnit.{1})→(K→ℝ)→ℝ := H 0
    let e0 : Option (Fin n ≃ PUnit.{1}) := flags 0
    have hs0 : allSplits b0 (q 0) := hch 0
    have hhS := allSplits_rename (pullHead R l.length) ht
    have hhT := allTests_rename (pullHead R l.length) htt
    have hJ := allSplits_tensorJoin hp (hq 0) hhS hs0
    have hT : allTests (tensorJoin (rename (pullHead R l.length) t) b0)
        (mixedGeometry p (q 0) b0 e0 (renameGeometry (pullHead R l.length) G) g0) 1 := by
      cases he : e0 with
      | none =>
        have ht0 : allTests b0 g0 1 := hct 0 he
        simpa only [he,mixedGeometry,edgeGeometry,one_mul,mul_one] using
          allTests_tensorJoin hp (hq 0) hhS hs0 hhT ht0
      | some e =>
        simpa only [he,mixedGeometry] using
          allTests_affineJoin e (rename (pullHead R l.length) t) b0
            (renameGeometry (pullHead R l.length) G) (hq 0) hs0 hhT
    have Hn := ih (R⊕Fin n) (fun j=>hl j.succ) (p:=p*q 0) (fun j=>flags j.succ)
      (mul_nonneg hp (hq 0)) (fun j=>hq j.succ)
      (allSplits_rename (afterHead R n l.length) hJ)
      (allTests_rename (afterHead R n l.length) hT)
      (fun j=>hch j.succ) (fun j=>hct j.succ)
    rw [show (∏ j : Fin (n::l).length, q j) = q 0 * ∏ j : Fin l.length, q j.succ from
      Fin.prod_univ_succ q]
    constructor
    · refine allSplits_inst (ColdStartV13.ImplicitRowStars.externalFintype l (R⊕Fin n)) (ColdStartV13.ImplicitRowStars.externalFintype (n::l) R) ?_
      simpa only [ColdStartV13.ImplicitRowStars.star,b0,mul_assoc] using Hn.1
    · refine allTests_inst (ColdStartV13.ImplicitRowStars.externalFintype l (R⊕Fin n)) (ColdStartV13.ImplicitRowStars.externalFintype (n::l) R) ?_
      simpa only [ColdStartV13.ImplicitRowStars.star,mixedStarGeometry,b0,g0,e0] using Hn.2

/-- The product of all untested children when child `j` is selected. -/
def otherChildren {n : ℕ} (q : Fin n→ℝ) (j : Fin n) : ℝ :=
  ∏ k, if k=j then 1 else q k

private theorem otherChildren_zero {n : ℕ} (q : Fin (n+1)→ℝ) :
    otherChildren q 0 = ∏ j : Fin n, q j.succ := by
  unfold otherChildren
  rw [Fin.prod_univ_succ]
  simp

private theorem otherChildren_succ {n : ℕ} (q : Fin (n+1)→ℝ) (j : Fin n) :
    otherChildren q j.succ = q 0 * otherChildren (fun k => q k.succ) j := by
  unfold otherChildren
  rw [Fin.prod_univ_succ]
  simp [(Fin.succ_ne_zero j).symm]

/-- An exterior slot of the original root is tested at that root,
while every child contributes its split cap. -/
theorem mixedStarGeometry_root (l : List ℕ) (R : Type u)
    (p : ℝ) (q : Fin l.length→ℝ) (ch : ChildTensors l K) (flags : AffineFlags l)
    (G : (R⊕Fin l.length)→(K→ℝ)→ℝ) (H : ChildGeometry l K) (i : R) (w : K→ℝ) :
    mixedStarGeometry l R p q ch flags G H (rootSlot l R i) w =
      (∏ j, q j)*G (.inl i) w := by
  induction l generalizing R p with
  | nil => simp [mixedStarGeometry,rootSlot,renameGeometry,Equiv.sumEmpty]
  | cons n l ih =>
    let S : Type u := R⊕Fin n
    change mixedStarGeometry l S (p*q 0) (fun j=>q j.succ) (fun j=>ch j.succ) (fun j=>flags j.succ)
      (renameGeometry (afterHead R n l.length)
        (mixedGeometry p (q 0) (ch 0) (flags 0) (renameGeometry (pullHead R l.length) G) (H 0)))
      (fun j=>H j.succ) (rootSlot l S (.inl i)) w = _
    rw [ih]
    rw [show (∏ j : Fin (n::l).length, q j) = q 0 * ∏ j : Fin l.length, q j.succ from Fin.prod_univ_succ q]
    have heA : (afterHead R n l.length).symm (.inl (.inl i)) = .inl (.inl i) := rfl
    have heB : (pullHead R l.length).symm (.inl (.inl i)) = .inl i := rfl
    simp only [renameGeometry,heA]
    cases flags 0 <;> simp only [mixedGeometry,edgeGeometry,Sum.elim_inl,renameGeometry,heB] <;> ring

/-- Closed form of the actual tested allowance for any exterior
child slot: test the nonlinear child at its own Hessian geometry, or
move the affine leaf test through its matrix to the original root
force. Every other child contributes only its split cap. -/
theorem mixedStarGeometry_child (l : List ℕ) (R : Type u)
    (p : ℝ) (q : Fin l.length→ℝ) (ch : ChildTensors l K) (flags : AffineFlags l)
    (G : (R⊕Fin l.length)→(K→ℝ)→ℝ) (H : ChildGeometry l K)
    (j : Fin l.length) (i : Fin (l.get j)) (w : K→ℝ) :
    mixedStarGeometry l R p q ch flags G H (childSlot l R j i) w =
      otherChildren q j * (match flags j with
        | none => p * H j (.inl i) w
        | some e => G (.inr j) (affinePush e (ch j) w)) := by
  induction l generalizing R p with
  | nil => exact Fin.elim0 j
  | cons n l ih =>
    let S : Type u := R⊕Fin n
    let nextG := renameGeometry (afterHead R n l.length)
      (mixedGeometry p (q 0) (ch 0) (flags 0) (renameGeometry (pullHead R l.length) G) (H 0))
    cases j using Fin.cases with
    | zero =>
      change mixedStarGeometry l S (p*q 0) (fun j=>q j.succ)
        (fun j=>ch j.succ) (fun j=>flags j.succ) nextG (fun j=>H j.succ) (rootSlot l S (.inr i)) w = _
      rw [mixedStarGeometry_root, otherChildren_zero]
      have heA : (afterHead R n l.length).symm (.inl (.inr i)) = .inr i := rfl
      have heB : (pullHead R l.length).symm (.inr PUnit.unit) = .inr 0 := rfl
      simp only [nextG,renameGeometry,heA]
      cases flags 0 with
      | none => rfl
      | some e => rfl
    | succ j =>
      change mixedStarGeometry l S (p*q 0) (fun k=>q k.succ)
        (fun k=>ch k.succ) (fun k=>flags k.succ) nextG (fun k=>H k.succ) (childSlot l S j i) w = _
      rw [ih,otherChildren_succ]
      have heA : (afterHead R n l.length).symm (.inr j) = .inl (.inr j) := rfl
      have heB : (pullHead R l.length).symm (.inl (.inr j)) = .inr j.succ := rfl
      simp only [nextG,renameGeometry,heA]
      cases flags 0 <;> cases flags j.succ <;>
        simp only [mixedGeometry,edgeGeometry,Sum.elim_inl,renameGeometry,heB] <;> ring

end
end ColdStartV13.ImplicitRowAffineStars
