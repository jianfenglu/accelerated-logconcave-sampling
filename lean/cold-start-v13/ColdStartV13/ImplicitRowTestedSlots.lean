import ColdStartV13.ImplicitRowTensorSlots

/-!
# Hilbert--Schmidt testing and one-edge joins in v13 Appendix A

This module identifies the actual tested-coordinate array on either
factor, preserves Hilbert--Schmidt energy under relabeling, and uses the
opposite factor's single-edge split bound. No ambient factor appears.
-/

namespace ColdStartV13.ImplicitRowTestedSlots

open Finset ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowContractions
open ColdStartV13.ImplicitRowTensorSlots

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]

private def keepLeft (p : B⊕PUnit.{1}→Prop) (x : B→K)
    (_hL : ∀ b, p (.inl b)) (hR : ∀ q, ¬p (.inr q)) : Subtype p → K
  | ⟨.inl b,_⟩ => x b
  | ⟨.inr q,h⟩ => False.elim (hR q h)

private def edgeMask (B : Type*) : B⊕PUnit.{1} → Prop := Sum.elim (fun _=>True) (fun _=>False)

private def externalEq : (B→K) ≃ (Subtype (edgeMask B)→K) where
  toFun x := keepLeft (edgeMask B) x (fun _=>trivial) (fun _=>id)
  invFun x b := x ⟨.inl b,trivial⟩
  left_inv _ := rfl
  right_inv x := by
    funext z
    obtain ⟨b|q,h⟩ := z
    · rfl
    · exact False.elim h

private def edgeEq : K ≃ ({b // ¬edgeMask B b}→K) where
  toFun k _ := k
  invFun x := x ⟨.inr PUnit.unit,id⟩
  left_inv _ := rfl
  right_inv x := by
    funext z
    obtain ⟨b|q,h⟩ := z
    · exact False.elim (h trivial)
    · exact congrArg x (Subtype.ext (congrArg Sum.inr (Subsingleton.elim _ _)))

private theorem instance_eq {I J : Type*} (s s' : Fintype I) (t t' : Fintype J)
    (q : I→J→ℝ) (c : ℝ) :
    @splitBound I J s t q c = @splitBound I J s' t' q c := by
  have hs : s=s' := Subsingleton.elim _ _
  have ht : t=t' := Subsingleton.elim _ _
  subst s'; subst t'; rfl

/-- Flattening a tensor with respect to its edge alone is an operator
from one edge coordinate to the array of other coordinates. -/
def edgeOp (b : Tensor (B⊕PUnit.{1}) K) (v : B→K) (s : K) : ℝ :=
  b (Sum.elim v (fun _=>s))

theorem edgeOp_bound [Nonempty B] {b : Tensor (B⊕PUnit.{1}) K} {c : ℝ}
    (h : allSplits b c) : splitBound (edgeOp b) c := by
  have h0 := h (edgeMask B)
    ⟨.inl (Classical.choice ‹Nonempty B›),trivial⟩ ⟨.inr PUnit.unit,id⟩
  have h1 : splitBound (flatten b (edgeMask B)) c :=
    (instance_eq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp h0
  have hh := splitBound_reindex h1 (externalEq (B := B) (K := K)) (edgeEq (B := B) (K := K))
  have he : (fun u v => flatten b (edgeMask B) (externalEq u) (edgeEq v)) = edgeOp b := by
    funext u v
    unfold flatten edgeOp
    apply congrArg b
    funext z
    cases z <;> simp [edgeMask,externalEq,edgeEq] <;> rfl
  rwa [he] at hh

private def hsArray {S : Type*} [Finite S] (t : S→ℝ) : ℝ :=
  Real.sqrt (@energy S (Fintype.ofFinite _) t)

private theorem hsArray_eq_norm {S : Type*} [Fintype S] (t : S→ℝ) :
    hsArray t = Real.sqrt (energy t) := by
  unfold hsArray
  exact congrArg Real.sqrt (congrArg (fun f : Fintype S => @energy S f t) (Subsingleton.elim _ _))

private theorem hsArray_reindex {S T : Type*} [Fintype S] [Fintype T] (e : S ≃ T) (t : T→ℝ) :
    hsArray (t ∘ e) = hsArray t := by
  rw [hsArray_eq_norm,hsArray_eq_norm,energy_reindex]

/-- Hilbert--Schmidt energy of a tensor in orthonormal coordinates. -/
def hsNorm (t : Tensor A K) : ℝ := hsArray t

private def reindexMix : ((A→K)×K) ≃ ((A⊕PUnit.{1})→K) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.punitArrowEquiv K).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The already-tested tensor is arbitrary on the left; the opposite
factor is controlled only by its untested edge split. The entire
contraction costs its ordinary operator bound, with no dimension
factor or additional tested assumption. -/
theorem hs_tensorJoin_left [Nonempty B] (a : Tensor (A⊕PUnit.{1}) K)
    {b : Tensor (B⊕PUnit.{1}) K} {c : ℝ} (hc : 0≤c) (hb : allSplits b c) :
    hsNorm (tensorJoin a b) ≤ c * hsNorm a := by
  let F := edgeOp b
  let T := fun x : K × (A→K) => reindexMix (A:=A) (K:=K) (x.2,x.1)
  let t := a ∘ T
  let e : ((A⊕B)→K) ≃ (B→K) × (A→K) :=
    (Equiv.sumArrowEquivProdArrow A B K).trans (Equiv.prodComm _ _)
  have he : tensorJoin a b = (fun x : (B→K)×(A→K) =>
      ∑ k, F x.1 k * t (k,x.2)) ∘ e := by
    funext z
    unfold tensorJoin
    change _ = ∑ k, F (fun j => z (.inr j)) k * t (k,fun i=>z (.inl i))
    apply sum_congr rfl
    intro k _
    rw [mul_comm]
    rfl
  have ht : hsArray t = hsNorm a :=
    hsArray_reindex ((Equiv.prodComm K (A→K)).trans (reindexMix (A:=A) (K:=K))) a
  rw [hsNorm,he,hsArray_reindex,← ht]
  simpa only [hsArray_eq_norm] using tested_hs_join hc (edgeOp_bound hb) t

/-- Test an arbitrary external slot by a vector in the coordinate
basis: the remaining free slots retain their original labels. -/
def testAt (t : Tensor A K) (i : A) (w : K→ℝ)
    (x : {j // j≠i}→K) : ℝ :=
  ∑ k, w k * t (fun j => if h : j=i then k else x ⟨j,h⟩)

private def removeLeft (i : A) : (({j // j≠i}⊕B)→K) ≃ ({j : A⊕B // j≠.inl i}→K) where
  toFun g
    | ⟨.inl j,h⟩ => g (.inl ⟨j,fun hj=>h (congrArg Sum.inl hj)⟩)
    | ⟨.inr j,_⟩ => g (.inr j)
  invFun h
    | .inl j => h ⟨.inl j.val,fun hh=>j.property (Sum.inl_injective hh)⟩
    | .inr j => h ⟨.inr j,Sum.inr_ne_inl⟩
  left_inv g := by funext j; cases j <;> rfl
  right_inv g := by funext j; obtain ⟨j | j,h⟩ := j <;> rfl

/-- Relabeling between the shared edge and removing an external slot.
This is an exact linear identity of the arrays before taking any norm. -/
def testLeftOnEdge (a : Tensor (A⊕PUnit.{1}) K) (i : A) (w : K→ℝ) :
    Tensor ({j // j≠i}⊕PUnit.{1}) K :=
  fun x => ∑ k, w k * a (Sum.elim
    (fun j => if h : j=i then k else x (.inl ⟨j,h⟩))
    (fun _=> x (.inr PUnit.unit)))

omit [Fintype A] [Fintype B] in
/-- Testing an external slot on the left commutes exactly with the
contraction of the different shared edge. -/
theorem testAt_tensorJoin_left (a : Tensor (A⊕PUnit.{1}) K) (b : Tensor (B⊕PUnit.{1}) K)
    (i : A) (w : K→ℝ) :
    testAt (tensorJoin a b) (.inl i) w =
      tensorJoin (testLeftOnEdge a i w) b ∘ (removeLeft (B:=B) i).symm := by
  funext z
  unfold testAt tensorJoin testLeftOnEdge
  simp only [Function.comp_apply, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro tw _
  apply sum_congr rfl
  intro k _
  congr 1
  apply congrArg₂ (·*·)
  · apply congrArg a
    funext j
    cases j with
    | inl j =>
      by_cases hj : j=i
      · simp [hj]
      · simp [hj, removeLeft]
    | inr q => rfl
  · apply congrArg b
    funext j
    cases j with
    | inl j => simp [removeLeft]
    | inr q => rfl

private def removeOnly (i : A) :
    {j : A⊕PUnit.{1} // j≠.inl i} ≃ ({j // j≠i}⊕PUnit.{1}) where
  toFun
    | ⟨.inl j,h⟩ => .inl ⟨j,fun hj=>h (congrArg Sum.inl hj)⟩
    | ⟨.inr q,_⟩ => .inr q
  invFun
    | .inl j => ⟨.inl j.val,fun h=>j.property (Sum.inl_injective h)⟩
    | .inr q => ⟨.inr q,Sum.inr_ne_inl⟩
  left_inv g := by obtain ⟨j | q,h⟩ := g <;> rfl
  right_inv g := by cases g <;> rfl

theorem testLeftOnEdge_hs (a : Tensor (A⊕PUnit.{1}) K) (i : A) (w : K→ℝ) :
    hsNorm (testLeftOnEdge a i w) = hsNorm (testAt a (.inl i) w) := by
  let e := Equiv.arrowCongr (removeOnly i).symm (Equiv.refl K)
  have he : testLeftOnEdge a i w = testAt a (.inl i) w ∘ e := by
    funext x
    unfold testLeftOnEdge testAt
    apply sum_congr rfl
    intro k _
    apply congrArg (w k * ·)
    apply congrArg a
    funext j
    cases j with
    | inl j =>
      by_cases hj : j=i
      · simp [hj]
      · simp [hj,e,removeOnly]
    | inr q =>
      cases q
      simp [e,removeOnly]
  rw [hsNorm,hsNorm,he,hsArray_reindex]

/-- Actual left external slot test, with the original vector input.
The statement is independent of the dimension and of the norm used to
bound the designated vector test in the tested factor. -/
theorem testAt_tensorJoin_left_hs_bound [Nonempty B]
    (a : Tensor (A⊕PUnit.{1}) K) {b : Tensor (B⊕PUnit.{1}) K}
    {c : ℝ} (hc : 0≤c) (hb : allSplits b c) (i : A) (w : K→ℝ) :
    hsNorm (testAt (tensorJoin a b) (.inl i) w) ≤
      c * hsNorm (testAt a (.inl i) w) := by
  rw [testAt_tensorJoin_left]
  change hsArray _ ≤ _
  rw [hsArray_reindex]
  exact (hs_tensorJoin_left (testLeftOnEdge a i w) hc hb).trans_eq
    (by rw [testLeftOnEdge_hs])

/-- Rename slots without changing the numerical tensor entries. -/
def rename {S T : Type*} (e : S ≃ T) (t : Tensor S K) : Tensor T K :=
  fun x => t (x ∘ e)

private def removeEquiv {S T : Type*} (e : S ≃ T) (i : S) :
    {j // j≠i} ≃ {j // j≠e i} where
  toFun x := ⟨e x.val,fun h=>x.property (e.injective h)⟩
  invFun y := ⟨e.symm y.val,fun h=>y.property ((e.apply_symm_apply y.val).symm.trans (congrArg e h))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

/-- Testing is invariant under slot relabeling. -/
theorem testAt_rename_hs {S T : Type*} [Fintype S] [Fintype T]
    (e : S ≃ T) (t : Tensor S K) (i : S) (w : K→ℝ) :
    hsNorm (testAt (rename e t) (e i) w) = hsNorm (testAt t i w) := by
  let E := Equiv.arrowCongr (removeEquiv e i).symm (Equiv.refl K)
  have he : testAt (rename e t) (e i) w = testAt t i w ∘ E := by
    funext x
    unfold testAt rename
    apply sum_congr rfl
    intro k _
    apply congrArg (w k * ·)
    apply congrArg t
    funext j
    by_cases h : j=i
    · simp [h]
    · simp [E,removeEquiv, h, e.injective.eq_iff]
  rw [hsNorm,hsNorm,he,hsArray_reindex]

omit [Fintype A] [Fintype B] in
/-- Switching the two tensor factors just changes the order of their
remaining exterior slots. -/
theorem tensorJoin_comm (a : Tensor (A⊕PUnit.{1}) K) (b : Tensor (B⊕PUnit.{1}) K) :
    rename (Equiv.sumComm A B) (tensorJoin a b) = tensorJoin b a := by
  funext x
  unfold rename tensorJoin
  exact sum_congr rfl fun _ _ => by rw [mul_comm]; rfl

/-- Actual right external slot test, with no dimension factor. -/
theorem testAt_tensorJoin_right_hs_bound [Nonempty A]
    {a : Tensor (A⊕PUnit.{1}) K} (b : Tensor (B⊕PUnit.{1}) K)
    {c : ℝ} (hc : 0≤c) (ha : allSplits a c) (j : B) (w : K→ℝ) :
    hsNorm (testAt (tensorJoin a b) (.inr j) w) ≤ c * hsNorm (testAt b (.inl j) w) := by
  have he := testAt_rename_hs (Equiv.sumComm A B) (tensorJoin a b) (.inr j) w
  have hE : hsNorm (testAt (tensorJoin b a) (.inl j) w) =
      hsNorm (testAt (tensorJoin a b) (.inr j) w) := by
    rw [← tensorJoin_comm a b]
    exact he
  rw [← hE]
  exact testAt_tensorJoin_left_hs_bound b hc ha j w

/-- Source-style anisotropic testing allowance. The per-slot norm can
be a different Hessian quadratic norm on each factor; the inequality
is in product form to include zero test vectors. -/
def allTests (t : Tensor A K) (G : A → (K→ℝ) → ℝ) (c : ℝ) : Prop :=
  ∀ i w, hsNorm (testAt t i w) ≤ c * G i w

/-- Join propagation for the source anisotropic tests. Precisely the
tested tensor contributes its tested constant; each other tensor
contributes only an ordinary split constant. This form permits local
Hessian geometry on the outer force and global row geometry on any
inner displacement. -/
theorem allTests_tensorJoin [Nonempty A] [Nonempty B]
    {a : Tensor (A⊕PUnit.{1}) K} {b : Tensor (B⊕PUnit.{1}) K}
    {ha : (A⊕PUnit.{1}) → (K→ℝ) → ℝ} {hb : (B⊕PUnit.{1}) → (K→ℝ) → ℝ}
    {p q pT qT : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hp' : allSplits a p) (hq' : allSplits b q)
    (hpa : allTests a ha pT) (hqb : allTests b hb qT) :
    allTests (tensorJoin a b)
      (Sum.elim (fun i w => (pT*q)*ha (.inl i) w) (fun j w => (p*qT)*hb (.inl j) w)) 1 := by
  intro s w
  cases s with
  | inl i =>
    rw [Sum.elim_inl,one_mul]
    exact (testAt_tensorJoin_left_hs_bound a hq hq' i w).trans
      ((mul_le_mul_of_nonneg_left (hpa (.inl i) w) hq).trans_eq (by ring))
  | inr j =>
    rw [Sum.elim_inr,one_mul]
    exact (testAt_tensorJoin_right_hs_bound b hp hp' j w).trans
      ((mul_le_mul_of_nonneg_left (hqb (.inl j) w) hp).trans_eq (by ring))
omit [Fintype A] [Fintype B] in
/-- Move a vector test across a factor with one exterior slot. This
is the source's affine-leaf test rule: the vector arriving at the
neighboring force is the actual matrix applied to the input vector. -/
theorem test_right_single_transfer (a : Tensor (A⊕PUnit.{1}) K)
    (b : Tensor (PUnit.{1}⊕PUnit.{1}) K) (w : K→ℝ) :
    testAt (tensorJoin a b) (.inr PUnit.unit) w =
      testAt a (.inr PUnit.unit)
        (fun s => ∑ k, w k * b (Sum.elim (fun _=>k) (fun _=>s))) := by
  funext z
  unfold testAt tensorJoin
  simp_rw [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro k _
  apply congrArg (w k * ·)
  conv_rhs => rw [mul_comm]
  apply congrArg₂ (·*·)
  · apply congrArg a
    funext j
    cases j with
    | inl j => simp
    | inr u => cases u; simp
  · apply congrArg b
    funext j
    rcases j with u|u <;> cases u <;> simp

end
end ColdStartV13.ImplicitRowTestedSlots
