import ColdStartV13.ImplicitRowBlockHessian

/-! A full normalized tested HS budget bounds every heterogeneous
center/normal block restriction of an actual terminal derivative. -/

open Finset
namespace ColdStartV13.GainAxisTestedRestriction

noncomputable section
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowLinearSplit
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

/-- Coordinate restriction of the remaining free slots can only
reduce the tested Hilbert--Schmidt energy. The lifted test has
exactly its original norm; no count of other blocks enters. -/
theorem allTests_restrictSlots (T : Tensor S (B×K)) (b : S→B) {c : ℝ}
    (hT : allTests T (fun _ w=>Real.sqrt (energy w)) c) :
    allTests (restrictSlots T b) (fun _ w=>Real.sqrt (energy w)) c := by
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
    rw [show (∑ z, ((U ∘ E) z)^2) = ∑ z ∈ univ.map E, (U z)^2 from (sum_map univ E (fun z => (U z)^2)).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => sq_nonneg (U z))
  change hsNorm (testAt (restrictSlots T b) i v) ≤ c * Real.sqrt (energy v)
  have h := hT i (fun j => V₁ j)
  have hv : Real.sqrt (energy (fun j => V₁ j)) = Real.sqrt (energy v) := by
    rw [sqrt_energy_eq_norm,includeBlock_norm,← sqrt_energy_eq_norm]
  change hsNorm U ≤ c * Real.sqrt (energy (fun j => V₁ j)) at h
  rw [hv] at h
  rw [he]
  refine le_trans ?_ h
  simp only [hsNorm,hsArray_eq_norm]
  exact Real.sqrt_le_sqrt hEnergy

end
end ColdStartV13.GainAxisTestedRestriction
