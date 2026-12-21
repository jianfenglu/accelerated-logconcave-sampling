import ColdStartV13.V13SignedAngularMatrixJetJoin
import ColdStartV13.ImplicitRowStars
open Set Filter Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.SignedAngularMatrixJetJoin
open ColdStartV13.SignedAngularSkewReinsert
namespace ColdStartV13.SignedAngularMatrixProductSlots
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "R"=>W→L[ℝ]W
abbrev MatSlots (n:ℕ):=OpenSlots n⊕PUnit.{1}

def slotJoin (n m:ℕ):(OpenSlots n⊕OpenSlots m)≃MatSlots (n+m) where
  toFun
  | .inl (.inl i)=>.inl (.inl i)
  | .inl (.inr i)=>.inl (.inr (Fin.castAdd m i))
  | .inr (.inl j)=>.inr j
  | .inr (.inr j)=>.inl (.inr (Fin.natAdd n j))
  invFun
  | .inl (.inl i)=>.inl (.inl i)
  | .inr j=>.inr (.inl j)
  | .inl (.inr k)=>Sum.elim (fun i=>.inl (.inr i)) (fun j=>.inr (.inr j)) (finSumFinEquiv.symm k)
  left_inv x:=by
    rcases x with (i|i)|(j|j)
    · rfl
    · simp
    · rfl
    · simp
  right_inv x:=by
    rcases x with (i|i)|j
    · rfl
    · obtain ⟨k,rfl⟩:=finSumFinEquiv.surjective i
      cases k <;> simp
    · rfl

def flip (n:ℕ):MatSlots n≃MatSlots n:=Equiv.swap (.inl (.inl PUnit.unit)) (.inr PUnit.unit)

def LT {n:ℕ} (A:(Fin n→W)→R):Tensor (MatSlots n) ι:=
  fun w=>A (fun i=>basisDir (w (.inl (.inr i)))) (basisDir (w (.inr PUnit.unit))) (w (.inl (.inl PUnit.unit)))

def RT {n:ℕ} (A:(Fin n→W)→R):Tensor (MatSlots n) ι:=
  fun w=>A (fun i=>basisDir (w (.inl (.inr i)))) (basisDir (w (.inl (.inl PUnit.unit)))) (w (.inr PUnit.unit))

def prod {n m:ℕ} (A:(Fin n→W)→R) (B:(Fin m→W)→R): (Fin (n+m)→W)→R :=
  fun v=>(A (v ∘ Fin.castAdd m)).comp (B (v ∘ Fin.natAdd n))

theorem rotate {n:ℕ} (A:(Fin n→W)→R):RT A=rename (flip n) (LT A):=by
  funext w
  simp only [RT,LT,rename,Function.comp_apply,flip]
  simp [Equiv.swap_apply_of_ne_of_ne]

/-- Both free matrix slots and every derivative slot are restored
after contracting two inverse factors. The relabeling contributes
no derivative multiplicity and no Gaussian-dimensional price. -/
theorem linear_slot_join {n m:ℕ} (A:(Fin n→W)→R) (B:(Fin m→W)→R):
    LT (prod A B)=rename (slotJoin n m) (tensorJoin (LT A) (RT B)):=by
  funext w
  let U:=A (fun i=>basisDir (w (.inl (.inr (Fin.castAdd m i)))))
  let V:=B (fun i=>basisDir (w (.inl (.inr (Fin.natAdd n i)))))
  let x:=basisDir (w (.inr PUnit.unit))
  let P:W→L[ℝ]ℝ:=EuclideanSpace.proj (w (.inl (.inl PUnit.unit)))
  let Y:=P.comp U
  change Y (V x)=∑ k:ι,Y (basisDir k)*(V x) k
  conv_lhs=>rw [←one_vector (V x),map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem recursive_matrix_price {n m:ℕ} (A:(Fin n→W)→R) (B:(Fin m→W)→R) {a b:ℝ}
    (ha:0≤a) (hb:0≤b)
    (hA:allSplits (LT A) a ∧ allTests (LT A) (fun _ v=>Real.sqrt (energy v)) a)
    (hB:allSplits (LT B) b ∧ allTests (LT B) (fun _ v=>Real.sqrt (energy v)) b):
    allSplits (LT (prod A B)) (a*b) ∧ allTests (LT (prod A B)) (fun _ v=>Real.sqrt (energy v)) (a*b):=by
  let _ : Nonempty (OpenSlots n):=⟨.inl PUnit.unit⟩
  let _ : Nonempty (OpenSlots m):=⟨.inl PUnit.unit⟩
  have hbS:allSplits (RT B) b:=by
    rw [rotate]
    exact allSplits_rename (flip m) hB.1
  have hbT:allTests (RT B) (fun _ v=>Real.sqrt (energy v)) b:=by
    rw [rotate]
    exact allTests_rename (flip m) hB.2
  have hT:=allTests_tensorJoin ha hb hA.1 hbS hA.2 hbT
  have hu:allTests (tensorJoin (LT A) (RT B)) (fun _ v=>Real.sqrt (energy v)) (a*b):=by
    intro j v
    cases j with
    | inl j=>simpa only [Sum.elim_inl,one_mul] using hT (.inl j) v
    | inr j=>simpa only [Sum.elim_inr,one_mul] using hT (.inr j) v
  rw [linear_slot_join]
  exact ⟨allSplits_rename _ (allSplits_tensorJoin ha hb hA.1 hbS),allTests_rename _ hu⟩
end
end ColdStartV13.SignedAngularMatrixProductSlots
#print axioms ColdStartV13.SignedAngularMatrixProductSlots.recursive_matrix_price

