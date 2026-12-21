import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.BigOperators

namespace ColdStartV13.VisitStackPaidRiesz
open ContinuousLinearMap InnerProductSpace Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Riesz coordinate of the actual covector, with radius paid only
in the W/G coordinates, never in the entering center. -/
def pairPaid (r : ℝ) (g : (X×(X×X))→L[ℝ]ℝ) : Option Bool→X
  | none => (toDual ℝ X).symm (g.comp (ContinuousLinearMap.inl ℝ X (X×X)))
  | some b => let j := if b then ContinuousLinearMap.inr ℝ X X else ContinuousLinearMap.inl ℝ X X
              r⁻¹ • (toDual ℝ X).symm
                (g.comp ((ContinuousLinearMap.inr ℝ X (X×X)).comp j))

def pairCoord : Option Bool→X×(X×X)→X
  | none,v => v.1
  | some false,v => v.2.1
  | some true,v => v.2.2

theorem pair_test {r : ℝ} (hr : r≠0) (g : (X×(X×X))→L[ℝ]ℝ) (v : X×(X×X)) :
    (∑ i : Option Bool,inner ℝ (pairPaid r g i) (pairCoord i (v.1,r • v.2)))=g v := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [pairPaid,pairCoord,ite_true,Prod.smul_fst,Prod.smul_snd,
    real_inner_smul_left,real_inner_smul_right]
  have h₀ (k : X→L[ℝ]ℝ) (w : X) : inner ℝ ((toDual ℝ X).symm k) w=k w := by
    rw [←toDual_apply_apply]
    exact congrArg (fun f : X→L[ℝ]ℝ=>f w) ((toDual ℝ X).apply_symm_apply k)
  have hmul (x : ℝ) : r*(r⁻¹*x)=x := by rw [←mul_assoc,mul_inv_cancel₀ hr,one_mul]
  simp only [h₀,hmul]
  change g (v.1,0)+(g (0,(0,v.2.2))+g (0,(v.2.1,0)))=g v
  rw [←map_add,←map_add]
  congr 1
  ext <;> simp

def rootPaid (g : (X×X)→L[ℝ]ℝ) : Bool→X
  | false => (toDual ℝ X).symm (g.comp (ContinuousLinearMap.inl ℝ X X))
  | true => (toDual ℝ X).symm (g.comp (ContinuousLinearMap.inr ℝ X X))

end
end ColdStartV13.VisitStackPaidRiesz
#print axioms ColdStartV13.VisitStackPaidRiesz.pair_test
