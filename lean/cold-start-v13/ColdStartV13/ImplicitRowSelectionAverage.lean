import ColdStartV13.ImplicitRowAffineExpansion
import ColdStartV13.ImplicitRowSelectedControls
import ColdStartV13.ImplicitRowFiniteRecurrence

/-!
# Combining exact affine selections into a single ordered budget

Selected terms have different routed Hessian energies. Their mixture
is measured by the squared-energy average with the same coefficient
weights as the exact Boolean product expansion. No extra
combinatorial factor from the number of affine selections is used.
-/

namespace ColdStartV13.ImplicitRowSelectionAverage

open Finset Polynomial ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowSelectedControls ColdStartV13.ImplicitRowContractions
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowMajorant
open private ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq from ColdStartV13.ImplicitRowMajorant

noncomputable section

variable {B J : Type*} [Fintype B] [Fintype J]

/-- Finite normalized energy average. If all weights are zero, the
usual real division makes the result zero, which is appropriate. -/
def averageEnergy (w q : B→ℝ) : ℝ := (∑ i, w i*q i)/(∑ i,w i)

omit [Fintype J] in
theorem averageEnergy_nonneg (w q : B→ℝ) (hw : ∀ i,0≤w i) (hq : ∀ i,0≤q i) :
    0≤averageEnergy w q :=
  div_nonneg (sum_nonneg fun i _=>mul_nonneg (hw i) (hq i)) (sum_nonneg fun i _=>hw i)

omit [Fintype J] in
theorem total_mul_averageEnergy (w q : B→ℝ) (hw : ∀ i,0≤w i) :
    (∑ i,w i)*averageEnergy w q = ∑ i,w i*q i := by
  unfold averageEnergy
  by_cases he : (∑ i,w i)=0
  · have hi (i : B) : w i=0 :=
      le_antisymm ((single_le_sum (fun j _=>hw j) (mem_univ i)).trans_eq he) (hw i)
    simp [hi]
  · field_simp [he]

/-- A mixture of selected local squared Hessian budgets preserves
the row Hessian comparison, with no change of the row constant. -/
theorem averageEnergy_row_bound (w : B→ℝ) (v : J→ℝ) (Q : J→B→ℝ) {L H : ℝ}
    (hw : ∀ i,0≤w i) (hL : 0≤L) (hH : 0≤H)
    (hR : ∀ i,∑ j, v j*Q j i≤L*H) :
    (∑ j,v j*averageEnergy w (Q j))≤L*H := by
  have hs : 0≤∑ i,w i := sum_nonneg (fun i _=>hw i)
  rcases hs.eq_or_lt with h0|hp
  · simp [averageEnergy,← h0,mul_nonneg hL hH]
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (∑ i,w i)*(∑ j,v j*averageEnergy w (Q j)) =
        ∑ i,w i*(∑ j,v j*Q j i) := by
      rw [mul_sum]
      simp_rw [mul_left_comm (∑ i,w i),total_mul_averageEnergy w _ hw,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
    _ ≤ ∑ i,w i*(L*H) :=
      sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hR i) (hw i)
    _ = _ := sum_mul _ _ _ |>.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The split and tested controls of the whole original chain-rule
term from the exact affine selections, with a single mixed energy. -/
theorem affineExpansion_rms_controls {n : ℕ} (c : Composition n)
    (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (b : (Fin c.length→Bool)→ℝ)
    (Q : (Fin c.length→Bool)→(PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ)
    (hb : ∀ β,0≤b β) (hQ : ∀ β s w,0≤Q β s w)
    (hs : ∀ β,allSplits (selectedTensor c q u d β) (b β))
    (ht : ∀ β,allTests (selectedTensor c q u d β) (fun s w=>Real.sqrt (Q β s w)) (b β)) :
    allSplits (coeffTensor (q.compAlongComposition (u+d) c)) (∑ β,b β) ∧
    allTests (coeffTensor (q.compAlongComposition (u+d) c))
      (fun s w=>Real.sqrt (averageEnergy b (fun β=>Q β s w))) (∑ β,b β) := by
  have he := compAlongComposition_selected_controls c q u d b
    (fun β s w=>b β*Real.sqrt (Q β s w)) hs
      (fun β s w=>by simpa only [one_mul] using ht β s w)
  refine ⟨he.1,fun s w=>?_⟩
  have h0 := he.2 s w
  rw [one_mul] at h0
  have hm := averageEnergy_nonneg b (fun β=>Q β s w) hb (fun β=>hQ β s w)
  exact h0.trans (weighted_test_sqrt hb (fun β=>hQ β s w) (sum_nonneg fun β _=>hb β)
    hm le_rfl (le_of_eq (total_mul_averageEnergy b (fun β=>Q β s w) hb).symm))

/-- The source Taylor coefficient weights after selecting either
the affine contribution (only degree one) or the displacement. -/
def selectionFactor {n : ℕ} (c : ℕ→ℝ) (γ : Composition n) (β : Fin γ.length→Bool) : ℝ :=
  (2:ℝ)^γ.length * ∏ j, if β j then (if γ.blocksFun j=1 then 1 else 0) else c (γ.blocksFun j)

/-- Summing the actual selections reproduces the polynomial
coefficient of the source geometric summand term by term. -/
theorem selectionFactor_sum {n : ℕ} (c : ℕ→ℝ) (γ : Composition n) :
    (∑ β,selectionFactor c γ β)=geomFactor c γ := by
  classical
  unfold selectionFactor geomFactor
  rw [← mul_sum]
  let f (j : Fin γ.length) (b : Bool) : ℝ :=
    if b then (if γ.blocksFun j=1 then 1 else 0) else c (γ.blocksFun j)
  change (2:ℝ)^γ.length * (∑ β : Fin γ.length→Bool,∏ j,f j (β j)) = _
  rw [← Fintype.prod_sum f]
  simp_rw [coeff_C_mul]
  rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  apply congrArg ((2:ℝ)^γ.length * ·)
  apply prod_congr rfl
  intro j _
  have hj : 0 < γ.blocksFun j := γ.blocks_pos (List.get_mem _ _)
  have hj' : γ.blocksFun j≤n := γ.blocks_le (List.get_mem _ _) 
  rw [coeff_add, ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq hj hj']
  simp [f,coeff_X,eq_comm,add_comm]

end
end ColdStartV13.ImplicitRowSelectionAverage
