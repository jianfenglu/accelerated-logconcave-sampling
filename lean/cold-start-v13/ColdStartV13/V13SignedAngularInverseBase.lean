import ColdStartV13.V13SignedAngularMatrixJetCurry
import ColdStartV13.V13SignedAngularMatrixProductSlots
import ColdStartV13.V13SignedAngularLinearTest
open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.ImplicitRowStarCML
open ColdStartV13.SignedAngularMatrixJetCurry ColdStartV13.SignedAngularMatrixProductSlots
open ColdStartV13.SignedAngularLinearTest
namespace ColdStartV13.SignedAngularInverseBase
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "R"=>W→L[ℝ]W

def zeroSlots : Bool≃MatSlots 0 where
  toFun | false=>.inl (.inl PUnit.unit) | true=>.inr PUnit.unit
  invFun
    | .inl (.inl _)=>false
    | .inl (.inr i)=>Fin.elim0 i
    | .inr _=>true
  left_inv := fun x=>by cases x <;> rfl
  right_inv := fun x=>by
    rcases x with (⟨⟩|i)|⟨⟩
    · rfl
    · exact Fin.elim0 i
    · rfl

theorem const_inverse_factor (J:R):
    allSplits (LT (fun (_:Fin 0→W)=>J)) ‖J‖ ∧
    allTests (LT (fun (_:Fin 0→W)=>J)) (fun _ v=>Real.sqrt (energy v)) ‖J‖:=by
  let T:=fun v:Bool→ι=>linearMatrix J (v false) (v true)
  have hE:LT (fun (_:Fin 0→W)=>J)=rename zeroSlots T:=by
    funext v
    rfl
  let C : W [×1]→L[ℝ]W:=(continuousMultilinearCurryFin1 ℝ W W).symm J
  have hS:=first_coeff_allSplits J
  have hF:LT (fun (_:Fin 0→W)=>J)=rename (slots 0).symm (coeffTensor C):=by
    funext v
    have hk : (slots 0).symm (.inr 0)=.inr PUnit.unit:=by
      change (slots 0).symm (.inr (Fin.last 0))=_
      rw [←slots_edge,(slots 0).symm_apply_apply]
    have ho : (slots 0).symm (.inl PUnit.unit)=.inl (.inl PUnit.unit):=by
      rw [←slots_out,(slots 0).symm_apply_apply]
    change J (basisDir (v (.inr PUnit.unit))) (v (.inl (.inl PUnit.unit)))=
      C (fun i=>basisDir (v ((slots 0).symm (.inr i)))) (v ((slots 0).symm (.inl PUnit.unit)))
    simp only [C,continuousMultilinearCurryFin1_symm_apply,hk,ho]
  constructor
  · rw [hF]
    exact allSplits_rename (slots 0).symm hS
  · rw [hE]
    exact allTests_rename zeroSlots (linear_two_slot J)
end
end ColdStartV13.SignedAngularInverseBase
#print axioms ColdStartV13.SignedAngularInverseBase.const_inverse_factor

