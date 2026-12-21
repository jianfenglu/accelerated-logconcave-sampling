import ColdStartV13.VisitLocalInverseChains
import ColdStartV13.V13GainBoundedInverse

namespace ColdStartV13.VisitLocalInverseDeviation
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowStars ColdStartV13.VisitLocalInverseChains
open ColdStartV13.V13GainBoundedInverse
open ContinuousLinearMap

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem M_split (A : E I) : allSplits (M A : TwoEnded (I:=I) PEmpty.{1}) ‖A‖ := by
  let e := (toEnds 0).trans (Equiv.sumCongr (Equiv.refl Bool) (Equiv.equivOfIsEmpty (Fin 0) PEmpty.{1}))
  have hh := allSplits_rename e (first_coeff_allSplits A)
  convert hh using 1
  funext t
  unfold M Coeff rename coeffTensor
  simp only [Function.comp_apply]
  change A (basisDir (t (.inl true))) (t (.inl false)) = A (basisDir (t (e (.inr 0)))) (t (e (.inl PUnit.unit)))
  rfl

private theorem M_right_split (A B : E I) {c : ℝ} (hc : 0≤c)
    (hA : allSplits (M A : TwoEnded (I:=I) PEmpty.{1}) c) :
    allSplits (M (A*B) : TwoEnded (I:=I) PEmpty.{1}) (c*‖B‖) := by
  have hh := allSplits_rename
    (Equiv.sumCongr (Equiv.refl Bool) (rightUnit (A:=PEmpty.{1}))) (allSplits_rename (openEdges PEmpty.{1} PEmpty.{1})
      (allSplits_tensorJoin hc (norm_nonneg B) (allSplits_rename (edge true PEmpty.{1}).symm hA)
        (allSplits_rename (edge false PEmpty.{1}).symm (M_split B))))
  have he : right (M A : TwoEnded (I:=I) PEmpty.{1}) B = (M (A*B) : TwoEnded (I:=I) PEmpty.{1}) := by
    exact right_Coeff (fun _ : PEmpty.{1}→V I=>A) B
  rw [← he]
  exact hh

private theorem M_test_output_right (A B : E I) {G : (I→ℝ)→ℝ} {a : ℝ}
    (hA : allTests (M A : TwoEnded (I:=I) PEmpty.{1}) (fun _=>G) a) (w : I→ℝ) :
    hsNorm (testAt (M (A*B) : TwoEnded (I:=I) PEmpty.{1}) (.inl false) w) ≤ a*‖B‖*G w := by
  let X := rename (edge true PEmpty.{1}).symm (M A : TwoEnded (I:=I) PEmpty.{1})
  let Y := rename (edge false PEmpty.{1}).symm (M B : TwoEnded (I:=I) PEmpty.{1})
  let k : PUnit.{1}⊕PEmpty.{1} := .inl PUnit.unit
  have he : right (M A : TwoEnded (I:=I) PEmpty.{1}) B = (M (A*B) : TwoEnded (I:=I) PEmpty.{1}) :=
    right_Coeff (fun _ : PEmpty.{1}→V I=>A) B
  rw [← he]
  change hsNorm (testAt (rename (Equiv.sumCongr (Equiv.refl Bool) (rightUnit (A:=PEmpty.{1})))
    (rename (openEdges PEmpty.{1} PEmpty.{1}) (tensorJoin X Y))) (.inl false) w)≤_
  have hFirst := testAt_rename_hs (Equiv.sumCongr (Equiv.refl Bool) (rightUnit (A:=PEmpty.{1})))
    (rename (openEdges PEmpty.{1} PEmpty.{1}) (tensorJoin X Y)) (openEdges PEmpty.{1} PEmpty.{1} (.inl k)) w
  have hSecond := testAt_rename_hs (openEdges PEmpty.{1} PEmpty.{1}) (tensorJoin X Y) (.inl k) w
  have hTest := hFirst.trans hSecond
  change hsNorm (testAt (right (M A : TwoEnded (I:=I) PEmpty.{1}) B) (.inl false) w) = hsNorm (testAt (tensorJoin X Y) (.inl k) w) at hTest
  have hB : allSplits Y ‖B‖ := allSplits_rename _ (M_split B)
  have ht := testAt_tensorJoin_left_hs_bound X (norm_nonneg B) hB k w
  have h : hsNorm (testAt X (.inl k) w)≤a*G w := by
    have he' := testAt_rename_hs (edge true PEmpty.{1}).symm (M A : TwoEnded (I:=I) PEmpty.{1}) (.inl false) w
    exact he'.trans_le (hA (.inl false) w)
  exact hTest.trans_le (ht.trans ((mul_le_mul_of_nonneg_left h (norm_nonneg B)).trans_eq (by ring)))

private theorem M_test_input_left (A B : E I) {G : (I→ℝ)→ℝ} {b : ℝ}
    (hB : allTests (M B : TwoEnded (I:=I) PEmpty.{1}) (fun _=>G) b) (w : I→ℝ) :
    hsNorm (testAt (M (A*B) : TwoEnded (I:=I) PEmpty.{1}) (.inl true) w) ≤ ‖A‖*b*G w := by
  let X := rename (edge true PEmpty.{1}).symm (M A : TwoEnded (I:=I) PEmpty.{1})
  let Y := rename (edge false PEmpty.{1}).symm (M B : TwoEnded (I:=I) PEmpty.{1})
  let k : PUnit.{1}⊕PEmpty.{1} := .inl PUnit.unit
  have he : left A (M B : TwoEnded (I:=I) PEmpty.{1}) = (M (A*B) : TwoEnded (I:=I) PEmpty.{1}) :=
    left_Coeff A (fun _ : PEmpty.{1}→V I=>B)
  rw [← he]
  change hsNorm (testAt (rename (Equiv.sumCongr (Equiv.refl Bool) (leftUnit (A:=PEmpty.{1})))
    (rename (openEdges PEmpty.{1} PEmpty.{1}) (tensorJoin X Y))) (.inl true) w)≤_
  have hFirst := testAt_rename_hs (Equiv.sumCongr (Equiv.refl Bool) (leftUnit (A:=PEmpty.{1})))
    (rename (openEdges PEmpty.{1} PEmpty.{1}) (tensorJoin X Y)) (openEdges PEmpty.{1} PEmpty.{1} (.inr k)) w
  have hSecond := testAt_rename_hs (openEdges PEmpty.{1} PEmpty.{1}) (tensorJoin X Y) (.inr k) w
  have hTest := hFirst.trans hSecond
  change hsNorm (testAt (left A (M B : TwoEnded (I:=I) PEmpty.{1})) (.inl true) w) = hsNorm (testAt (tensorJoin X Y) (.inr k) w) at hTest
  have hA : allSplits X ‖A‖ := allSplits_rename _ (M_split A)
  have ht := testAt_tensorJoin_right_hs_bound Y (norm_nonneg A) hA k w
  have h : hsNorm (testAt Y (.inl k) w)≤b*G w := by
    have he' := testAt_rename_hs (edge false PEmpty.{1}).symm (M B : TwoEnded (I:=I) PEmpty.{1}) (.inl true) w
    exact he'.trans_le (hB (.inl true) w)
  exact hTest.trans_le (ht.trans ((mul_le_mul_of_nonneg_left h (norm_nonneg A)).trans_eq (by ring)))

/-- For a near-identity inverse, testing the correction J−I uses UJ
or JU according to its *tested* slot, never transferring curvature
through an uncontrolled Euclidean metric. -/
theorem good_inverse_deviation {X : Type} (U : X→E I) (x : X)
    {G : (I→ℝ)→ℝ} {c : ℝ} (hc : 0≤c) (hG : ∀ w,0≤G w) (hU : ‖U x‖≤1/2)
    (h : good G (M (U x) : TwoEnded (I:=I) PEmpty.{1}) c) :
    good G (M (J U x-1) : TwoEnded (I:=I) PEmpty.{1}) (2*c) := by
  let j := J U x
  have hu : ‖U x‖<1 := hU.trans_lt (by norm_num)
  have h₁ : (1-U x)*j=1 := J_mul_left U x hu
  have h₂ : j*(1-U x)=1 := Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hu)
  have hUJ : j-1=U x*j := by rw [← h₁,sub_mul,one_mul]; noncomm_ring
  have hJU : j-1=j*U x := by rw [← h₂,mul_sub,mul_one]; noncomm_ring
  have hj : ‖j‖≤2 := J_norm_le_two U x hU ContinuousLinearMap.norm_id_le
  refine ⟨?_,?_⟩
  · change allSplits (M (j-1) : TwoEnded (I:=I) PEmpty.{1}) _
    rw [hUJ]
    have hh := M_right_split (U x) j hc h.1
    intro mask h0 h1 v w
    exact (hh mask h0 h1 v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hj hc).trans_eq (mul_comm c 2))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro i w
    change hsNorm (testAt (M (j-1) : TwoEnded (I:=I) PEmpty.{1}) i w)≤_
    rcases i with (b|i)
    · cases b
      · rw [hUJ]
        exact (M_test_output_right (U x) j h.2 w).trans
          (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hj hc).trans_eq (mul_comm c 2)) (hG w))
      · rw [hJU]
        exact (M_test_input_left j (U x) h.2 w).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hc) (hG w))
    · exact PEmpty.elim i

end
end ColdStartV13.VisitLocalInverseDeviation

#print axioms ColdStartV13.VisitLocalInverseDeviation.good_inverse_deviation
