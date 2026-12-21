import ColdStartV13.ClockActualIdealJointBanks
import ColdStartV13.VisitFreshProductBasis
open Set Finset
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML
namespace ColdStartV13.VisitFreshRawOp
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ClockFittedAllSlots
open ColdStartV13.GainAxisWeightedInverse
open scoped BigOperators
noncomputable section

private theorem split_entry {A I : Type} [Fintype A] [Fintype I] {M : A→I→ℝ} {c : ℝ}
    (h : splitBound M c) (v : A) (k : I) : |M v k|≤c := by
  classical
  let f := fun x : A=>if x=v then (1:ℝ) else 0
  let g := fun x : I=>if x=k then (1:ℝ) else 0
  have he := h f g
  simpa [action,energy,f,g,mul_ite,ite_mul] using he

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
omit [DecidableEq I] in
theorem bank_entry {D : Type} [Fintype D] (M : (D→I)→I→I→ℝ) {H : (I→ℝ)→ℝ} {c t : ℝ}
    (h : Bound M H c t) (w : D→I) (i j : I) : |M w i j|≤c := by
  classical
  let f : D⊕PUnit.{1}→I := Sum.elim w (fun _=>i)
  have he := edgeOp_bound h.1
  have he' : splitBound (edgeOp (matrixTensor M)) c :=
    (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq _ inferInstance _ inferInstance _ _).mp he
  exact split_entry he' f j

omit [DecidableEq I] in
private theorem val_norm (v : W) (i : I) : |v i|≤‖v‖ := by
  have hh := (ColdStartV13.VisitFreshProductBasis.hilbert (EuclideanSpace.basisFun I ℝ)).coord v i
  simpa using hh

private theorem vector_cap (v : W) {c : ℝ} (h : ∀ i, |v i|≤c) : ‖v‖≤(Fintype.card I:ℝ)*c := by
  calc _ = ‖∑ i,v i • basisDir i‖ := congrArg norm (basisDir_sum v).symm
       _ ≤ ∑ i,‖v i • basisDir i‖ := norm_sum_le _ _
       _ ≤ ∑ _ : I,c := Finset.sum_le_sum fun i _=> by simpa [norm_smul,basisDir,Real.norm_eq_abs] using h i
       _ = _ := by simp

private theorem operator_cap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (P : W→L[ℝ]H)
    {c : ℝ} (hc : 0≤c) (hb : ∀ i,‖P (basisDir i)‖≤c) : ‖P‖≤(Fintype.card I:ℝ)*c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : P v=∑ i,v i • P (basisDir i) := by conv_lhs=>rw [←basisDir_sum v,map_sum];simp
  rw [he]
  calc _ ≤ ∑ i,‖v i • P (basisDir i)‖ := norm_sum_le _ _
       _ ≤ ∑ _ : I,‖v‖*c := Finset.sum_le_sum fun i _=>by
            rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul (val_norm v i) (hb i) (norm_nonneg _) (norm_nonneg _)
       _ = _ := by simp;ring

/-- This inexpensive dimension loss is harmless in a term multiplying
O(ε₀^∞). It turns the entrywise raw derivative evidence into a genuine
native operator norm without imposing a new uniform field bound. -/
theorem derivative (M : W→Op) (w : W) {H : (I→ℝ)→ℝ} {p t : ℝ} (hp : 0≤p)
    (hb : Bound (b1 M w) H p t) : ‖fderiv ℝ M w‖≤(Fintype.card I:ℝ)^3*p := by
  let n : ℝ := Fintype.card I
  have he (k j i : I) : |((fderiv ℝ M w (basisDir k)) (basisDir j)) i|≤p :=
    bank_entry (b1 M w) hb (fun _=>k) i j
  have hvec (k j : I) : ‖(fderiv ℝ M w (basisDir k)) (basisDir j)‖≤n*p := vector_cap _ (he k j)
  have hn : 0≤n := Nat.cast_nonneg _
  have hmatrix (k : I) : ‖fderiv ℝ M w (basisDir k)‖≤n*(n*p) := operator_cap _ (by positivity) (hvec k)
  exact (operator_cap _ (show 0≤n*(n*p) by positivity) hmatrix).trans_eq (by dsimp [n];ring)
#print axioms bank_entry
#print axioms derivative
end
end ColdStartV13.VisitFreshRawOp
