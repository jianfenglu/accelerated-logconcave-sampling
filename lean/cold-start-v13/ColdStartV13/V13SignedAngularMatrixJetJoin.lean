import ColdStartV13.V13SignedAngularSkewReinsert
import ColdStartV13.ImplicitRowLinearSplit
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.SignedAngularSkewReinsert
namespace ColdStartV13.SignedAngularMatrixJetJoin
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "R"=>W→L[ℝ]W
abbrev OpenSlots (n:ℕ):=PUnit.{1}⊕Fin n

/-- Tensor order: external matrix row, derivative directions, then
the edge carrying the contracted matrix column. -/
def leftTensor {n:ℕ} (A:W [×n]→L[ℝ]R) : Tensor (OpenSlots n⊕PUnit.{1}) ι :=
  fun w=>A (fun i=>basisDir (w (.inl (.inr i)))) (basisDir (w (.inr PUnit.unit))) (w (.inl (.inl PUnit.unit)))

/-- The other factor exposes the input matrix column: the joined
edge is that factor's output row. -/
def rightTensor {n:ℕ} (A:W [×n]→L[ℝ]R) : Tensor (OpenSlots n⊕PUnit.{1}) ι :=
  fun w=>A (fun i=>basisDir (w (.inl (.inr i)))) (basisDir (w (.inl (.inl PUnit.unit)))) (w (.inr PUnit.unit))

def productTensor {n m:ℕ} (A:W [×n]→L[ℝ]R) (B:W [×m]→L[ℝ]R):
    Tensor (OpenSlots n⊕OpenSlots m) ι :=
  fun w=>(A (fun i=>basisDir (w (.inl (.inr i))))).comp
      (B (fun i=>basisDir (w (.inr (.inr i))))) (basisDir (w (.inr (.inl PUnit.unit)))) (w (.inl (.inl PUnit.unit)))

/-- The physical composition in the inverse jet recursion is
exactly a single join of the corresponding ordered tensors. -/
theorem product_eq_join {n m:ℕ} (A:W [×n]→L[ℝ]R) (B:W [×m]→L[ℝ]R):
    productTensor A B=tensorJoin (leftTensor A) (rightTensor B):=by
  funext w
  let U:=A (fun i=>basisDir (w (.inl (.inr i))))
  let V:=B (fun i=>basisDir (w (.inr (.inr i))))
  let x:=basisDir (w (.inr (.inl PUnit.unit)))
  let P:W→L[ℝ]ℝ:=EuclideanSpace.proj (w (.inl (.inl PUnit.unit)))
  let Y:=P.comp U
  change Y (V x)=∑ k:ι,Y (basisDir k)*(V x) k
  conv_lhs=>rw [←one_vector (V x),map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,mul_comm]

/-- A true matrix-jet product preserves the entire split and tested
factor prices across the numerical weighted inverse recurrence. -/
theorem product_split_test {n m:ℕ} (A:W [×n]→L[ℝ]R) (B:W [×m]→L[ℝ]R) {a b:ℝ}
    (ha:0≤a) (hb:0≤b)
    (hA:allSplits (leftTensor A) a ∧ allTests (leftTensor A) (fun _ v=>Real.sqrt (energy v)) a)
    (hB:allSplits (rightTensor B) b ∧ allTests (rightTensor B) (fun _ v=>Real.sqrt (energy v)) b):
    allSplits (productTensor A B) (a*b) ∧ allTests (productTensor A B) (fun _ v=>Real.sqrt (energy v)) (a*b):=by
  let _ : Nonempty (OpenSlots n):=⟨.inl PUnit.unit⟩
  let _ : Nonempty (OpenSlots m):=⟨.inl PUnit.unit⟩
  rw [product_eq_join]
  refine ⟨allSplits_tensorJoin ha hb hA.1 hB.1,?_⟩
  have h:=allTests_tensorJoin ha hb hA.1 hB.1 hA.2 hB.2
  intro i v
  cases i with
  | inl i=>simpa only [Sum.elim_inl,one_mul] using h (.inl i) v
  | inr i=>simpa only [Sum.elim_inr,one_mul] using h (.inr i) v
end
end ColdStartV13.SignedAngularMatrixJetJoin
#print axioms ColdStartV13.SignedAngularMatrixJetJoin.product_eq_join
#print axioms ColdStartV13.SignedAngularMatrixJetJoin.product_split_test

