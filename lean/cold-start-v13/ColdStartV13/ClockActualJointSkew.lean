import ColdStartV13.ClockFittedPhysicalProduct
import ColdStartV13.ImplicitRowBlockLift

namespace ColdStartV13.ClockActualJointSkew

open Set Finset
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTensorPadding
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ClockFittedAllSlots
open ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.ImplicitRowStars
open scoped ContDiff
open private ColdStartV13.ForceCumulantPullback.zeroExtension_on_range
  ColdStartV13.ForceCumulantPullback.zeroExtension_off_range from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ClockAllSlotMatrixProduct.pad_uniform
  ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor from ColdStartV13.ClockAllSlotMatrixProduct

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "B" => Option Bool
local notation "W" => V I
local notation "J" => V (B×I)
local notation "WO" => W→L[ℝ]W
local notation "JO" => J→L[ℝ]J

def realAdj : WO→L[ℝ]WO :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

def blockCLM (o i : B) : WO→L[ℝ]JO :=
  (ContinuousLinearMap.compL ℝ J W J (includeBlock o)).comp
    ((ContinuousLinearMap.compL ℝ J W W).flip (projectBlock i))

def jointPiece (M : W→WO) (o i : B) : J→JO :=
  blockCLM o i ∘ M ∘ projectBlock (some false)

/-- The actual ideal skew on the W/G blocks of the fitted ambient.
The centre is a retained (zero skew) block. -/
def jointSkew (M : W→WO) : J→JO :=
  fun z=>jointPiece M (some false) (some true) z -
    jointPiece (realAdj ∘ M) (some true) (some false) z

private theorem matrix_entry_adjoint (P : WO) (i j : I) :
    entry (realAdj P) i j = entry P j i := by
  have hh := ContinuousLinearMap.adjoint_inner_right P (basisDir i) (basisDir j)
  simpa [entry,basisDir,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,realAdj] using hh

private theorem rawBank_realAdj (M : W→WO) (x : W) (n : ℕ) (hM : ContDiff ℝ n M) :
    rawBank (realAdj ∘ M) x n = transpose (rawBank M x n) := by
  funext w i j
  unfold rawBank transpose
  rw [realAdj.iteratedFDeriv_comp_left (hM.contDiffAt (x:=x)) le_rfl]
  exact matrix_entry_adjoint _ _ _

private def slotBlk {D : Type} (o i : B) : Slots D→B
  | .inl (.inl _) => some false
  | .inl (.inr _) => o
  | .inr _ => i

def jointEmbedding {D : Type} (o i : B) (k : Slots D) : I ↪ B×I :=
  blockEmbedding (slotBlk o i k)

private theorem partial_entry (P : WO) (o i : B) (b c : B) (j k : I) :
    entry (blockCLM o i P) (b,j) (c,k) =
      if b=o ∧ c=i then entry P j k else 0 := by
  change (includeBlock o (P (projectBlock i (basisDir (c,k))))) (b,j) = _
  rw [projectBlock_basis,includeBlock_apply]
  by_cases hb : b=o <;> by_cases hc : c=i <;> simp [hb,hc,entry]

omit [DecidableEq I] in
private theorem partial_iterated (M : W→WO) (o i : B) (z : J) (n : ℕ)
    (hM : ContDiff ℝ n M) (v : Fin n→J) :
    iteratedFDeriv ℝ n (jointPiece M o i) z v =
      blockCLM o i (iteratedFDeriv ℝ n M (projectBlock (some false) z)
        (fun k=>projectBlock (some false) (v k))) := by
  let π : J→L[ℝ]W := projectBlock (some false)
  have hd : ContDiff ℝ n (M ∘ π) := hM.comp π.contDiff
  change iteratedFDeriv ℝ n ((blockCLM o i) ∘ (M ∘ π)) z v = _
  rw [(blockCLM o i).iteratedFDeriv_comp_left (hd.contDiffAt (x:=z)) le_rfl,
    π.iteratedFDeriv_comp_right hM z le_rfl]
  rfl

/-- Coordinate identity of the exact padded physical W/G derivative bank.
A derivative in either non-W input block is genuinely zero. -/
private theorem partial_rawBank (M : W→WO) (o i : B) (z : J) (n : ℕ) (hM : ContDiff ℝ n M) :
    matrixTensor (rawBank (jointPiece M o i) z n) =
      padTensor (jointEmbedding o i) (matrixTensor (rawBank M (projectBlock (some false) z) n)) := by
  classical
  funext w
  let e := jointEmbedding (I:=I) (D:=Fin n) o i
  let T := matrixTensor (rawBank M (projectBlock (some false) z) n)
  change _=padTensor e T w
  unfold matrixTensor rawBank
  rw [partial_iterated M o i z n hM]
  change entry (blockCLM o i (iteratedFDeriv ℝ n M (projectBlock (some false) z)
      (fun k=>projectBlock (some false) (basisDir (w (.inl (.inl k)))))))
      (w (.inl (.inr PUnit.unit))) (w (.inr PUnit.unit)) = _
  rw [show ∀ P : WO, entry (blockCLM o i P) (w (.inl (.inr PUnit.unit))) (w (.inr PUnit.unit)) =
      if (w (.inl (.inr PUnit.unit))).1=o ∧ (w (.inr PUnit.unit)).1=i
      then entry P (w (.inl (.inr PUnit.unit))).2 (w (.inr PUnit.unit)).2 else 0
      from fun P=>partial_entry P o i _ _ _ _]
  by_cases hs : w ∈ Set.range (slotsEmbedding e)
  · obtain ⟨v,rfl⟩ := hs
    rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
    simp only [slotsEmbedding_apply,e,jointEmbedding,blockEmbedding,Function.Embedding.coeFn_mk,
      slotBlk, and_self, ite_true, projectBlock_basis]
    rfl
  · rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hs]
    split_ifs with hw <;> try rfl
    have hBad : ∃ k : Fin n, (w (.inl (.inl k))).1 ≠ some false := by
      by_contra h
      apply hs
      refine ⟨fun s=>(w s).2,funext ?_⟩
      intro s
      apply Prod.ext
      · rcases s with (⟨k|p⟩|p)
        · exact (not_not.mp (fun hk=>h ⟨k,hk⟩)).symm
        · cases p
          exact hw.1.symm
        · cases p
          exact hw.2.symm
      · rfl
    obtain ⟨k,hk⟩ := hBad
    have hZero : (fun k=>projectBlock (some false) (basisDir (w (.inl (.inl k))))) k=0 := by
      simp [projectBlock_basis,hk]
    rw [(iteratedFDeriv ℝ n M (projectBlock (some false) z)).map_coord_zero k hZero]
    rfl

private theorem rawBank_sub {D : Type} [Fintype D] [DecidableEq D]
    (F G : V D→V D→L[ℝ]V D) (z : V D) (n : ℕ)
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    rawBank (fun w=>F w-G w) z n = fun v i j=>rawBank F z n v i j-rawBank G z n v i j := by
  funext v i j
  unfold rawBank
  change entry (iteratedFDeriv ℝ n (F-G) z (fun k=>basisDir (v k))) i j = _
  rw [iteratedFDeriv_sub_apply hF.contDiffAt hG.contDiffAt]
  rfl

/-- Actual ambient W/G skew operator on the very same joint coordinates
used by the fitted chart. All exterior slots use the sum of the ideal
continuous Hessian on W and on G. There is no centre contribution. -/
theorem jointSkew_raw_bound (M : W→WO) (z : J) (n : ℕ) (hM : ContDiff ℝ n M)
    (H : (I→ℝ)→ℝ) (hH : ∀ w,0≤H w) {p t : ℝ} (hp : 0≤p) (ht : 0≤t)
    (hB : Bound (rawBank M (projectBlock (some false) z) n) (fun v=>Real.sqrt (H v)) p t) :
    ContDiff ℝ n (jointSkew M) ∧
    Bound (rawBank (jointSkew M) z n)
      (fun v=>Real.sqrt (H (fun j=>v (some false,j))+H (fun j=>v (some true,j)))) (p+p) (t+t) := by
  let π : J→L[ℝ]W := projectBlock (some false)
  let M₁ := rawBank M (π z) n
  let M₂ := rawBank (realAdj ∘ M) (π z) n
  -- The Hessian quadratic must truly be positive semidefinite.
  have hM' : ContDiff ℝ n (realAdj ∘ M) := realAdj.contDiff.comp hM
  have hs₁ : ContDiff ℝ n (jointPiece M (some false) (some true)) :=
    (blockCLM (I:=I) (some false) (some true)).contDiff.comp (hM.comp π.contDiff)
  have hs₂ : ContDiff ℝ n (jointPiece (realAdj ∘ M) (some true) (some false)) :=
    (blockCLM (I:=I) (some true) (some false)).contDiff.comp (hM'.comp π.contDiff)
  have hBT : Bound M₂ (fun v=>Real.sqrt (H v)) p t := by
    dsimp [M₂]
    rw [rawBank_realAdj M (π z) n hM]
    unfold Bound
    rw [ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor]
    exact ⟨allSplits_rename _ hB.1,allTests_rename _ hB.2⟩
  have hP₁ := ColdStartV13.ClockAllSlotMatrixProduct.pad_uniform
    (jointEmbedding (D:=Fin n) (some false) (some true)) (matrixTensor M₁)
      (fun v=>Real.sqrt (H v)) hp hB.1 hB.2
  have hP₂ := ColdStartV13.ClockAllSlotMatrixProduct.pad_uniform
    (jointEmbedding (D:=Fin n) (some true) (some false)) (matrixTensor M₂)
      (fun v=>Real.sqrt (H v)) hp hBT.1 hBT.2
  have hRaw₁ := partial_rawBank M (some false) (some true) z n hM
  have hRaw₂ := partial_rawBank (realAdj ∘ M) (some true) (some false) z n hM'
  let F₁ := rawBank (jointPiece M (some false) (some true)) z n
  let F₂ := rawBank (jointPiece (realAdj ∘ M) (some true) (some false)) z n
  let HJ := fun v : B×I→ℝ=>Real.sqrt (H (fun j=>v (some false,j))+H (fun j=>v (some true,j)))
  have hDom {o i : B} (ho : o=some false ∨ o=some true) (hi : i=some false ∨ i=some true)
      (s : Slots (Fin n)) (w : B×I→ℝ) :
      Real.sqrt (H (w ∘ jointEmbedding o i s))≤HJ w := by
    rcases s with (⟨d|p₀⟩|p₀)
    · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hH _))
    · rcases ho with rfl|rfl
      · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hH _))
      · exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hH _))
    · rcases hi with rfl|rfl
      · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hH _))
      · exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hH _))
  have hF₁ : Bound F₁ HJ p t := by
    unfold Bound F₁
    rw [hRaw₁]
    exact ⟨hP₁.1,fun s w=>(hP₁.2 s w).trans (mul_le_mul_of_nonneg_left
      (hDom (Or.inl rfl) (Or.inr rfl) s w) ht)⟩
  have hF₂ : Bound F₂ HJ p t := by
    unfold Bound F₂
    rw [hRaw₂]
    exact ⟨hP₂.1,fun s w=>(hP₂.2 s w).trans (mul_le_mul_of_nonneg_left
      (hDom (Or.inr rfl) (Or.inl rfl) s w) ht)⟩
  refine ⟨hs₁.sub hs₂,?_⟩
  change Bound (rawBank (fun z=>jointPiece M (some false) (some true) z -
    jointPiece (realAdj ∘ M) (some true) (some false) z) z n) HJ (p+p) (t+t)
  rw [rawBank_sub _ _ _ _ hs₁ hs₂]
  have hNeg : Bound (fun v i j=>-F₂ v i j) HJ p t := by
    simpa using hF₂.smul (-1)
  simpa [sub_eq_add_neg,F₁,F₂] using hF₁.add hNeg

end
end ColdStartV13.ClockActualJointSkew
#print axioms ColdStartV13.ClockActualJointSkew.jointSkew_raw_bound
