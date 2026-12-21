import ColdStartV13.V13SignedAngularMatrixJetJoin
import ColdStartV13.V13GainProductCaps
import ColdStartV13.ImplicitRowStars
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.ImplicitRowStars
open ColdStartV13.V13GainProductCaps
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray
  ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm
  ColdStartV13.ImplicitRowTestedSlots.hsArray_reindex from ColdStartV13.ImplicitRowTestedSlots
namespace ColdStartV13.SignedAngularLinearTest
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι

@[instance_reducible] private def residualUnique (i:Bool):Unique {j:Bool // j≠i} where
  default := ⟨!i,by cases i <;> decide⟩
  uniq j := by
    apply Subtype.ext
    obtain ⟨v,hv⟩:=j
    cases i <;> cases v <;> simp_all

/-- Two-slot base factor: testing either a matrix input or its
output has exactly the Euclidean operator price. This is the
starting point for multiplying inverse-jet factors. -/
theorem linear_two_slot (L:W→L[ℝ]W):
    allTests (fun (v:Bool→ι)=>linearMatrix L (v false) (v true))
      (fun _ w=>Real.sqrt (energy w)) ‖L‖:=by
  intro i w
  let _ : Unique {j:Bool // j≠i}:=residualUnique i
  let e:ι≃({j:Bool // j≠i}→ι):=(Equiv.funUnique _ _).symm
  let T:=fun (v:Bool→ι)=>linearMatrix L (v false) (v true)
  let U:=testAt T i w
  have he:hsNorm U=Real.sqrt (energy (U ∘ e)):=by
    change ColdStartV13.ImplicitRowTestedSlots.hsArray U=_
    rw [←ColdStartV13.ImplicitRowTestedSlots.hsArray_reindex e U,
      ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm]
  have ee(j:ι)(k:{j:Bool // j≠i}):e j k=j:=rfl
  change hsNorm U ≤ _
  rw [he,←Real.sqrt_sq (norm_nonneg L),←Real.sqrt_mul (sq_nonneg ‖L‖)]
  refine Real.sqrt_le_sqrt ?_
  have hL:=linearMatrix_splitBound L
  cases i
  · have hE:(U ∘ e)=(fun j=>∑ k:ι,w k*linearMatrix L k j):=by
      funext j
      unfold Function.comp U testAt T
      simp only [↓reduceDIte]
      simp [ee]
    rw [hE]
    exact contracted_row_energy w (linearMatrix L) (norm_nonneg _) hL
  · have hE:(U ∘ e)=(fun j=>∑ k:ι,w k*linearMatrix L j k):=by
      funext j
      unfold Function.comp U testAt T
      simp [ee]
    rw [hE]
    exact contracted_row_energy w (fun k j=>linearMatrix L j k) (norm_nonneg _)
      (ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hL)
end
end ColdStartV13.SignedAngularLinearTest
#print axioms ColdStartV13.SignedAngularLinearTest.linear_two_slot

