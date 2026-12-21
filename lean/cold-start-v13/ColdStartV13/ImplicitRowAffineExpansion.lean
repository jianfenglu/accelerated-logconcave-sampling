import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.ImplicitRowTensorSums

/-!
# Exact expansion into displacement and affine children

The source composition coefficient is multilinear in the chosen
inner coefficient on each block. Expanding their sum gives precisely
one term for each Boolean selection, without additional multiplicity.
-/

namespace ColdStartV13.ImplicitRowAffineExpansion

open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSums

open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exterior_root {n : ℕ} (c : Composition n) :
    compositionExterior c (rootSlot c.blocks PUnit.{1} PUnit.unit) = .inl PUnit.unit := by
  unfold compositionExterior
  rw [Equiv.trans_apply]
  have he := congrArg (externalEquiv c.blocks PUnit.{1}).symm
    (externalEquiv_root c.blocks PUnit.{1} PUnit.unit)
  rw [Equiv.symm_apply_apply] at he
  rw [← he]
  rfl

private theorem exterior_child {n : ℕ} (c : Composition n)
    (j : Fin c.blocks.length) (k : Fin (c.blocks.get j)) :
    compositionExterior c (childSlot c.blocks PUnit.{1} j k) = .inr (c.embedding j k) := by
  unfold compositionExterior
  rw [Equiv.trans_apply]
  have he := congrArg (externalEquiv c.blocks PUnit.{1}).symm
    (externalEquiv_child c.blocks PUnit.{1} j k)
  rw [Equiv.symm_apply_apply] at he
  rw [← he]
  rfl

/-- For any actual ordered composition, keep one child coefficient
from the displacement series `u` or the affine series `d`. -/
def selectedChild {n : ℕ} (c : Composition n)
    (u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) (j : Fin c.blocks.length) :
    V ι [×(c.blocks.get j)]→L[ℝ] V ι :=
  if β j then d (c.blocks.get j) else u (c.blocks.get j)

/-- Actual coordinate tensor of one selected-child composition. -/
def selectedTensor {n : ℕ} (c : Composition n) (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) : Tensor (PUnit.{1}⊕Fin n) ι :=
  rename (compositionExterior c)
    (star c.blocks PUnit.{1} (rootCoeff c.blocks (q c.blocks.length))
      (childCoeff c.blocks (selectedChild c u d β)))

/-- Evaluate a selected tensor on the actual externally labeled word. -/
theorem selectedTensor_eval {n : ℕ} (c : Composition n) (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) (z : PUnit.{1}⊕Fin n→ι) :
    selectedTensor c q u d β z =
      ((q c.length) (fun j => (selectedChild c u d β j)
        (fun k=>basisDir (z (.inr (c.embedding j k)))))) (z (.inl PUnit.unit)) := by
  unfold selectedTensor rename
  rw [star_coeffMultilinear]
  simp only [Function.comp_apply,exterior_root,exterior_child]

/-- The exact affine/displacement expansion of an actual Fréchet
chain-rule term. Every child can be expanded independently, and all
(2^l) choices are counted exactly once. -/
theorem affineExpansion {n : ℕ} (c : Composition n)
    (q u d : FormalMultilinearSeries ℝ (V ι) (V ι)) :
    coeffTensor (q.compAlongComposition (u+d) c) =
      linearCombination (fun _ : Fin c.length→Bool => 1) (selectedTensor c q u d) := by
  funext z
  unfold coeffTensor linearCombination
  rw [FormalMultilinearSeries.compAlongComposition_apply]
  unfold FormalMultilinearSeries.applyComposition
  let v j := fun k : Fin (c.blocks.get j) => basisDir (z (.inr (c.embedding j k)))
  let w (j : Fin c.blocks.length) (b : Bool) := if b then (d (c.blocks.get j)) (v j) else (u (c.blocks.get j)) (v j)
  have hI : (fun j => ((u+d) (c.blocksFun j)) ((fun i=>basisDir (z (.inr i))) ∘ c.embedding j)) =
      fun j=>∑ b : Bool, w j b := by
    funext j
    simp [w,v,add_comm]
    rfl
  have hQ : (q c.length) (fun j=>∑ b : Bool,w j b) =
      ∑ β : Fin c.length→Bool, (q c.length) (fun j=>w j (β j)) :=
    (q c.length).map_sum (fun j b=>w j b)
  rw [hI,hQ]
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι => ℝ) (z (.inl PUnit.unit))
  change π (∑ β : Fin c.length→Bool, (q c.length) (fun j=>w j (β j))) = _
  rw [map_sum]
  apply sum_congr rfl
  intro β _
  rw [one_mul,selectedTensor_eval]
  apply congrArg π
  apply congrArg (q c.length)
  funext j
  unfold w selectedChild v
  split <;> rfl

end
end ColdStartV13.ImplicitRowAffineExpansion
