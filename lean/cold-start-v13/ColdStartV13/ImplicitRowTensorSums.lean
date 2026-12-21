import ColdStartV13.ImplicitRowStars
import ColdStartV13.GaussianSobolev

/-!
# Exact sums and slot symmetrization for the tested row estimates
-/

open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

namespace ColdStartV13.ImplicitRowTensorSums

open Finset ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {A J K : Type*} [Fintype A] [Fintype J] [Fintype K]

/-- Signed tensor combination. -/
def linearCombination (w : J→ℝ) (T : J→Tensor A K) : Tensor A K :=
  fun z => ∑ j, w j * T j z

private theorem splitBound_weighted {I L : Type*} [Fintype I] [Fintype L]
    (W : J → I → L → ℝ) (w c : J→ℝ) (hW : ∀ j, splitBound (W j) (c j)) :
    splitBound (fun i l => ∑ j, w j * W j i l) (∑ j, |w j| * c j) := by
  intro x y
  let b (j : J) : ℝ := ∑ i, x i*action (W j) y i
  have h (i : I) : action (fun i k => ∑ j, w j * W j i k) y i =
      ∑ j, w j * action (W j) y i := by
    unfold action
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
  have he : (∑ i, x i*action (fun i k => ∑ j, w j*W j i k) y i) = ∑ j, w j*b j := by
    simp_rw [h,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold b
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  calc
    _ ≤ ∑ j, |w j*b j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|w j| * c j)*Real.sqrt (energy x)*Real.sqrt (energy y) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hW j x y) (abs_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [← sum_mul,← sum_mul]

private theorem instance_eq {S T : Type*} (s s' : Fintype S) (t t' : Fintype T)
    (q : S→T→ℝ) (c : ℝ) :
    @splitBound S T s t q c = @splitBound S T s' t' q c := by
  have hs : s=s' := Subsingleton.elim _ _
  have ht : t=t' := Subsingleton.elim _ _
  subst s'; subst t'; rfl

/-- Weighted sum of complete split budgets, with no coordinate or
tensor-size factors. -/
theorem allSplits_linearCombination (w c : J→ℝ) (T : J→Tensor A K)
    (h : ∀ j, allSplits (T j) (c j)) :
    allSplits (linearCombination w T) (∑ j, |w j| * c j) := by
  intro p hp hn
  let W := fun j => flatten (T j) p
  have hW (j : J) : splitBound (W j) (c j) :=
    (instance_eq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp
      (h j p hp hn)
  exact (instance_eq inferInstance (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) _ _).mp
    (splitBound_weighted W w c hW)

omit [Fintype A] in
theorem testAt_linearCombination (w : J→ℝ) (T : J→Tensor A K) (i : A) (v : K→ℝ) :
    testAt (linearCombination w T) i v = fun z => ∑ j, w j*testAt (T j) i v z := by
  funext z
  unfold testAt linearCombination
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

private theorem hs_euclidean {I : Type*} [Fintype I] (x : I→ℝ) :
    Real.sqrt (energy x) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖ := by
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℝ I)
  change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖^2 = energy x at h
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

private theorem hs_sum {I : Type*} [Fintype I] (w : J→ℝ) (T : J→(I→ℝ)) :
    Real.sqrt (energy (fun i => ∑ j, w j*T j i)) ≤
      ∑ j, |w j| * Real.sqrt (energy (T j)) := by
  simp only [hs_euclidean]
  have he : (WithLp.toLp 2 (fun i => ∑ j, w j*T j i) : EuclideanSpace ℝ I) =
      ∑ j, w j • (WithLp.toLp 2 (T j) : EuclideanSpace ℝ I) := by
    apply PiLp.ext
    intro i
    change (∑ j,w j*T j i) = (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i) (∑ j,w j • WithLp.toLp 2 (T j))
    rw [map_sum]
    rfl
  rw [he]
  convert norm_sum_le univ (fun j => w j • (WithLp.toLp 2 (T j) : EuclideanSpace ℝ I)) using 1
  simp only [norm_smul,Real.norm_eq_abs]

/-- Exact anisotropic tested allowance of a signed weighted sum.
The common row Hessian can then aggregate the scalar weights by
the checked weighted Cauchy--Schwarz bound. -/
theorem allTests_linearCombination (w : J→ℝ) (T : J→Tensor A K)
    (G : J→A→(K→ℝ)→ℝ) (c : J→ℝ) (h : ∀ j, allTests (T j) (G j) (c j)) :
    allTests (linearCombination w T) (fun i v => ∑ j, |w j| * (c j*G j i v)) 1 := by
  intro i v
  rw [testAt_linearCombination,one_mul]
  simp only [hsNorm, ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm]
  have he (j : J) : Real.sqrt (energy (testAt (T j) i v)) ≤ c j*G j i v := by
    simpa only [hsNorm, ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm] using h j i v
  exact (hs_sum w (fun j=>testAt (T j) i v)).trans
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (abs_nonneg _))

/-- Canonical average over all order-`n` input permutations, leaving the
force output slot fixed. This is the ordinary Taylor symmetrization. -/
def symmetrize (n : ℕ) (t : Tensor (PUnit.{1}⊕Fin n) K) : Tensor (PUnit.{1}⊕Fin n) K :=
  linearCombination (fun _ : Equiv.Perm (Fin n) => (n.factorial:ℝ)⁻¹)
    (fun σ => rename (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) t)

/-- Full split norm does not grow under source symmetrization. -/
theorem allSplits_symmetrize {n : ℕ} {t : Tensor (PUnit.{1}⊕Fin n) K} {c : ℝ}
    (h : allSplits t c) : allSplits (symmetrize n t) c := by
  have h0 := allSplits_linearCombination (fun _ : Equiv.Perm (Fin n) => (n.factorial:ℝ)⁻¹)
    (fun _=>c) (fun σ => rename (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) t)
    (fun σ=>allSplits_rename (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) h)
  have hn : 0 < (n.factorial:ℝ) := by positivity
  simpa only [symmetrize,abs_of_nonneg (inv_nonneg.mpr hn.le),sum_const,card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul] using h0

/-- The tested budget after symmetrization is the average of its
permuted slot budgets. In particular this costs one when all tested
slots share the same geometry. -/
theorem allTests_symmetrize {n : ℕ} {t : Tensor (PUnit.{1}⊕Fin n) K}
    {G : (PUnit.{1}⊕Fin n)→(K→ℝ)→ℝ} (h : allTests t G 1) :
    allTests (symmetrize n t)
      (fun i v => ∑ σ : Equiv.Perm (Fin n), (n.factorial:ℝ)⁻¹ *
        G ((Equiv.sumCongr (Equiv.refl PUnit.{1}) σ).symm i) v) 1 := by
  have h0 := allTests_linearCombination (fun _ : Equiv.Perm (Fin n) => (n.factorial:ℝ)⁻¹)
    (fun σ => rename (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) t)
    (fun σ => renameGeometry (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) G)
    (fun _=>1) (fun σ=>allTests_rename (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) h)
  have hn : 0 < (n.factorial:ℝ) := by positivity
  simpa only [symmetrize,abs_of_nonneg (inv_nonneg.mpr hn.le),renameGeometry,one_mul] using h0

end
end ColdStartV13.ImplicitRowTensorSums
