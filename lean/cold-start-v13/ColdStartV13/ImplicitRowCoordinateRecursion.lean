import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.ImplicitRowTensorSums
import ColdStartV13.ImplicitRowTaylor

/-!
# The finite row Taylor equation in coordinate tensor form

This is the exact coefficient identity for the actual coupled row map,
including the full signed row sum, ordered composition factors and
factorial-normalized slot symmetrization. Split and tested allowances
are then a checked weighted sum of the allowances of those factors.
-/

namespace ColdStartV13.ImplicitRowCoordinateRecursion

open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums

open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Unsymmetrized tensor coefficient of a single finite row contribution. -/
def compositionTensor (n : ℕ) (q p : FormalMultilinearSeries ℝ (V ι) (V ι)) :
    Tensor (PUnit.{1}⊕Fin n) ι :=
  linearCombination (fun _ : Composition n => 1)
    (fun c=>coeffTensor (q.compAlongComposition p c))

theorem actual_row_coordinate_identity (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (i : J) (x : V ι) (n : ℕ) :
    coeffTensor (jet (fun z=>Y z i-d z i) x n) =
      linearCombination (A i) (fun j => symmetrize n
        (compositionTensor n (jet (f j) (Y x j)) (jet (fun z=>Y z j) x))) := by
  funext z
  let v := fun k : Fin n => basisDir (z (.inr k))
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))
  have hE := congrArg π (coupled_jet_apply A f Y d hY hf h i x n v)
  simp only [map_sum,map_smul,smul_eq_mul] at hE
  simp only [coeffTensor,linearCombination,symmetrize,compositionTensor,rename,
    Function.comp_apply,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,one_mul]
  simp_rw [← mul_sum]
  simpa only [π,v,Function.comp_def,PiLp.proj_apply] using hE

set_option maxHeartbeats 600000 in
/-- For the actual coupled coefficient, every split and every tested
slot is bounded by the sum of correctly relabeled term budgets.
This makes the current remaining hypotheses local to the ordered
composition factors, rather than arbitrary properties of the row jet. -/
theorem actual_row_coordinate_controls (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (i : J) (x : V ι) (n : ℕ) (C : J→Composition n→ℝ)
    (G : J→Composition n→(PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ)
    (hC : ∀ j c, allSplits (coeffTensor ((jet (f j) (Y x j)).compAlongComposition
      (jet (fun z=>Y z j) x) c)) (C j c))
    (hG : ∀ j c, allTests (coeffTensor ((jet (f j) (Y x j)).compAlongComposition
      (jet (fun z=>Y z j) x) c)) (G j c) 1) :
    allSplits (coeffTensor (jet (fun z=>Y z i-d z i) x n))
        (∑ j, |A i j| * ∑ c, C j c) ∧
    allTests (coeffTensor (jet (fun z=>Y z i-d z i) x n))
      (fun s w => ∑ j, |A i j| * ∑ σ : Equiv.Perm (Fin n),
        (n.factorial:ℝ)⁻¹ * ∑ c, G j c ((Equiv.sumCongr (Equiv.refl PUnit.{1}) σ).symm s) w) 1 := by
  rw [actual_row_coordinate_identity A f Y d hY hf h]
  let T := fun j => compositionTensor n (jet (f j) (Y x j)) (jet (fun z=>Y z j) x)
  have hs (j : J) : allSplits (T j) (∑ c,C j c) := by
    simpa only [T,compositionTensor, abs_one,one_mul] using
      allSplits_linearCombination (fun _=>1) (C j) _ (hC j)
  have ht (j : J) : allTests (T j) (fun s w=>∑ c,G j c s w) 1 := by
    simpa only [T,compositionTensor, abs_one,one_mul] using
      allTests_linearCombination (fun _=>1) _ (G j) (fun _=>1) (hG j)
  constructor
  · exact allSplits_linearCombination (A i) (fun j=>∑ c,C j c)
      (fun j=>symmetrize n (T j)) (fun j=>allSplits_symmetrize (hs j))
  · simpa only [one_mul] using
      allTests_linearCombination (A i) (fun j=>symmetrize n (T j))
        (fun j s w=>∑ σ : Equiv.Perm (Fin n),
          (n.factorial:ℝ)⁻¹ * ∑ c,G j c ((Equiv.sumCongr (Equiv.refl PUnit.{1}) σ).symm s) w)
        (fun _=>1) (fun j=>allTests_symmetrize (ht j))

end
end ColdStartV13.ImplicitRowCoordinateRecursion
