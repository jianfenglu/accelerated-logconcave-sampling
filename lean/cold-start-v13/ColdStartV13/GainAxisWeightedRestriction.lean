import ColdStartV13.ImplicitRowBlockHessian

/-! Heterogeneous block restriction with unreplaced anisotropic test geometry. -/

open Finset
namespace ColdStartV13.GainAxisWeightedRestriction

noncomputable section
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowBlockLift
open private hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

universe u
variable {S : Type*} {B K : Type u} [Fintype S] [Fintype B] [DecidableEq B] [Fintype K]

def restrictSlots (T : Tensor S (B×K)) (b : S→B) : Tensor S K :=
  fun z => T (fun i => (b i,z i))

private def restrictFree {i : S} (b : S→B) : ({j // j≠i}→K) ↪ ({j // j≠i}→B×K) where
  toFun z := fun j => (b j.1,z j)
  inj' := fun _ _ h => funext (fun j => congrArg Prod.snd (congrFun h j))

omit [Fintype S] in
private theorem restricted_test_eq (T : Tensor S (B×K)) (b : S→B)
    (i : S) (v : K→ℝ) (z : {j // j≠i}→K) :
    testAt (restrictSlots T b) i v z =
      testAt T i (fun j => includeBlock (b i) (WithLp.toLp 2 v : V K) j) (restrictFree b z) := by
  classical
  unfold testAt
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (b i)]
  · apply sum_congr rfl
    intro k _
    simp only [includeBlock_apply,ite_true]
    congr 1
    apply congrArg T
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp only [dite_eq_right h]; rfl
  · intro l _ hl
    apply sum_eq_zero
    intro k _
    simp [includeBlock_apply,hl]
  · simp

/-- A block-coordinate restriction keeps exactly the pullback of the
original weight function in the tested slot, without requiring coercivity. -/
theorem allTests_restrictSlots_pullback (T : Tensor S (B×K)) (b : S→B)
    (W : S → ((B×K)→ℝ) → ℝ) {c : ℝ} (hT : allTests T W c) :
    allTests (restrictSlots T b) (fun i w => W i (fun j =>
      includeBlock (b i) (WithLp.toLp 2 w : V K) j)) c := by
  classical
  intro i v
  let V₀ : V K := WithLp.toLp 2 v
  let V₁ := includeBlock (b i) V₀
  let U := testAt T i (fun j => V₁ j)
  let E := restrictFree (K:=K) (i:=i) b
  have he : testAt (restrictSlots T b) i v = U ∘ E :=
    funext (restricted_test_eq T b i v)
  have hEnergy : energy (U ∘ E) ≤ energy U := by
    unfold energy
    rw [show (∑ z, ((U ∘ E) z)^2) = ∑ z ∈ univ.map E, (U z)^2 from
      (sum_map univ E (fun z => (U z)^2)).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => sq_nonneg (U z))
  have h := hT i (fun j => V₁ j)
  change hsNorm U ≤ c * W i (fun j => V₁ j) at h
  change hsNorm (testAt (restrictSlots T b) i v) ≤ c * W i (fun j => V₁ j)
  rw [he]
  refine le_trans ?_ h
  simp only [hsNorm,hsArray_eq_norm]
  exact Real.sqrt_le_sqrt hEnergy

open ColdStartV13.ImplicitRowBlockHessian

/-- The true block Hessian, including a singular one, has no price
in the zero slots of a coordinate injection. -/
theorem blockReference_includeBlock (H : (K→ℝ)→ℝ) (h₀ : H 0 = 0)
    (b : B) (w : K→ℝ) :
    blockReference H (fun j => includeBlock b (WithLp.toLp 2 w : V K) j) = H w := by
  classical
  unfold blockReference
  rw [sum_eq_single b]
  · congr 1
    funext i
    simp [includeBlock_apply]
  · intro q _ hq
    rw [show (fun i => includeBlock b (WithLp.toLp 2 w : V K) (q,i)) = 0 by
      funext i
      simp [includeBlock_apply,hq]]
    exact h₀
  · simp

/-- Actual center/momentum subblocks use the same integrated Hessian,
without substituting an identity reference or paying a dimension factor. -/
theorem allTests_restrictSlots_hessian (T : Tensor S (B×K)) (b : S→B)
    (H : (K→ℝ)→ℝ) (h₀ : H 0 = 0) {c : ℝ}
    (hT : allTests T (fun _ w => Real.sqrt (blockReference H w)) c) :
    allTests (restrictSlots T b) (fun _ w => Real.sqrt (H w)) c := by
  intro i w
  have h := allTests_restrictSlots_pullback T b
    (fun _ w => Real.sqrt (blockReference H w)) hT i w
  simpa only [blockReference_includeBlock H h₀] using h

section Split

open ColdStartV13.CumulantMajorant
open private ColdStartV13.ImplicitRowTensorSlots.splitFor
  ColdStartV13.ImplicitRowTensorSlots.toSplitFor
  ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots

private def zeroExtend {A D : Type*} (e : A ↪ D) (x : A→ℝ) (j : D) : ℝ := by
  classical
  exact if h : ∃ i,e i=j then x (Classical.choose h) else 0

private theorem zeroExtend_in {A D : Type*} (e : A ↪ D) (x : A→ℝ) (i : A) :
    zeroExtend e x (e i)=x i := by
  let h : ∃ k,e k=e i := ⟨i,rfl⟩
  rw [zeroExtend,dite_eq_left h]
  congr 1
  exact e.injective (Classical.choose_spec h)

private theorem zeroExtend_out {A D : Type*} (e : A ↪ D) (x : A→ℝ) (j : D)
    (hj : j ∉ Set.range e) : zeroExtend e x j=0 := by
  unfold zeroExtend
  exact dite_eq_right (show ¬ ∃ i,e i=j from hj)

private theorem sum_zeroExtend_mul {A D : Type*} [Fintype A] [Fintype D]
    (e : A ↪ D) (x : A→ℝ) (f : D→ℝ) :
    ∑ j,zeroExtend e x j*f j=∑ i,x i*f (e i) := by
  classical
  rw [← sum_subset (subset_univ (univ.map e)) (fun j _ h=>?_)]
  · rw [sum_map]
    exact sum_congr rfl (fun j _=>by rw [zeroExtend_in])
  · have hj : j ∉ Set.range e := by
      rintro ⟨i,hi⟩
      exact h (mem_map.mpr ⟨i,mem_univ _,hi⟩)
    rw [zeroExtend_out e x j hj,zero_mul]

private theorem energy_zeroExtend {A D : Type*} [Fintype A] [Fintype D]
    (e : A ↪ D) (x : A→ℝ) : energy (zeroExtend e x)=energy x := by
  unfold energy
  simp only [pow_two]
  rw [sum_zeroExtend_mul]
  simp only [zeroExtend_in]

/-- A submatrix obtained by coordinate injections has no larger
split norm; the comparison tests extend by zero isometrically. -/
theorem splitBound_restrictEmbeddings {L R P Q : Type*}
    [Fintype L] [Fintype R] [Fintype P] [Fintype Q]
    (l : L ↪ P) (r : R ↪ Q) (M : P→Q→ℝ) {c : ℝ} (h : splitBound M c) :
    splitBound (fun i j=>M (l i) (r j)) c := by
  intro x y
  have hb := h (zeroExtend l x) (zeroExtend r y)
  unfold action at hb ⊢
  rw [sum_zeroExtend_mul,energy_zeroExtend,energy_zeroExtend] at hb
  conv at hb =>
    lhs
    arg 1
    enter [2,i,2]
    simp only [mul_comm (M _ _),sum_zeroExtend_mul]
    simp only [mul_comm (y _) (M _ _)]
  exact hb

omit [DecidableEq B] in
/-- Restrict the derivative coordinates in a mixed physical tensor.
This controls every split, including the central 2|2 split of order
three terminal jets. -/
theorem allSplits_restrictSlots (T : Tensor S (B×K)) (b : S→B) {c : ℝ} (hT : allSplits T c) :
    allSplits (restrictSlots T b) c := by
  classical
  intro p hpos hneg
  have h := hT p hpos hneg
  let L := fun (p : S→Prop) => {a // p a}
  let lift (q : S→Prop) : (L q→K) ↪ (L q→B×K) :=
    ⟨fun v j=>(b j.1,v j),fun _ _ h=>funext (fun j=>congrArg Prod.snd (congrFun h j))⟩
  unfold ColdStartV13.ImplicitRowTensorSlots.splitFor at h ⊢
  let _ : Fintype (Subtype p→K) := Fintype.ofFinite _
  let _ : Fintype ({s // ¬p s}→K) := Fintype.ofFinite _
  let _ : Fintype (Subtype p→B×K) := Fintype.ofFinite _
  let _ : Fintype ({s // ¬p s}→B×K) := Fintype.ofFinite _
  have hh : splitBound (flatten T p) c := h
  have hb := splitBound_restrictEmbeddings (lift p) (lift (fun a=>¬p a)) (flatten T p) hh
  have he : flatten (restrictSlots T b) p =
      fun x y => flatten T p (lift p x) (lift (fun a=>¬p a) y) := by
    funext x y
    unfold flatten restrictSlots
    congr 1
    funext a
    by_cases ha : p a <;> simp [ha,lift] <;> rfl
  rw [he]
  exact hb

end Split

end
end ColdStartV13.GainAxisWeightedRestriction
#print axioms ColdStartV13.GainAxisWeightedRestriction.allTests_restrictSlots_pullback

#print axioms ColdStartV13.GainAxisWeightedRestriction.allTests_restrictSlots_hessian

#print axioms ColdStartV13.GainAxisWeightedRestriction.allSplits_restrictSlots
