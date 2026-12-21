import ColdStartV13.VisitRuleArithmetic
import ColdStartV13.VisitGramArithmetic

/-!
# Traced assembly of the initial Fejér fit right hand side

The same formula includes columns for data equal to a standard basis
vector, as required to construct each initial affine coefficient row.
-/

namespace ColdStartV13.VisitRHSArithmetic

open Finset Quadrature QuadratureFit VisitArithmetic VisitDenseArithmetic VisitRuleArithmetic
open VisitGramArithmetic

noncomputable section

def rhsItem (p n j i : ℕ) (data : ℕ → ℝ) : Exec ℝ :=
  (fejerRun p n i).thenDo fun w =>
    (nodeRun p i).thenDo fun x =>
      (powRun x j).thenDo fun y =>
        (opMul w (data i)).thenDo fun c => opMul c y

theorem rhsItem_exact {p n j i : ℕ} (h : order n = 2^p) (data : ℕ → ℝ) :
    (rhsItem p n j i data).value =
      fejer n i * data i * (node (order n) i)^j := by
  simp only [rhsItem, Exec.thenDo, fejerRun_exact h, nodeRun_exact, powRun_exact, opMul, h]

theorem rhsItem_cost_le (p n j i : ℕ) (data : ℕ → ℝ) :
    (rhsItem p n j i data).tape.length ≤ 6*p+n*(6*n*i+7)+4*i+j+12 := by
  simp only [rhsItem, Exec.thenDo, opMul, nodeRun_cost, powRun_cost, List.length_cons, List.length_nil,
    List.length_append]
  have hh := fejerRun_cost_le p n i
  omega

def rhsRun (p n j : ℕ) (data : ℕ → ℝ) : Exec ℝ :=
  sumRun (rhsItem p n j · data) (order n+1)

def toGridData {n : ℕ} (f : Grid n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < order n+1 then f ⟨i,hi⟩ else 0

theorem rhsRun_exact {p n j : ℕ} (h : order n = 2^p) (data : Grid n → ℝ) :
    (rhsRun p n j (toGridData data)).value = rhs data j := by
  rw [rhsRun, sumRun_exact, rhs]
  simp_rw [rhsItem_exact h]
  have ht := Fin.sum_univ_eq_sum_range (fun i =>
    fejer n i * toGridData data i * (node (order n) i)^j) (order n+1)
  apply ht.symm.trans
  apply sum_congr rfl
  intro i _
  unfold toGridData
  rw [dite_eq_left i.isLt]

theorem rhsRun_cost_le (p n j : ℕ) (data : ℕ → ℝ) :
    (rhsRun p n j data).tape.length ≤
      (order n+1)*(6*p+n*(6*n*(order n)+7)+4*(order n)+j+13) := by
  unfold rhsRun
  apply (sumRun_cost_le _ _ (6*p+n*(6*n*(order n)+7)+4*(order n)+j+12) ?_).trans_eq (by ring)
  intro i hi
  have hh : i ≤ order n := by omega
  have h1 := Nat.mul_le_mul_left n
    (Nat.add_le_add_right (Nat.mul_le_mul_left (6*n) hh) 7)
  have h2 := Nat.mul_le_mul_left 4 hh
  exact (rhsItem_cost_le p n j i data).trans (by omega)

theorem rhs_of_single {n : ℕ} (j : ℕ) (i : Grid n) :
    rhs (Pi.single i 1) j = fejer n i * (node (order n) i)^j := by
  unfold rhs
  rw [sum_eq_single i]
  · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- This is the lightweight assembly used for fitting all the standard
basis data. It avoids computing a dense zero-filled RHS for each column. -/
def basisRhsItem (p n j i : ℕ) : Exec ℝ :=
  (fejerRun p n i).thenDo fun w =>
    (nodeRun p i).thenDo fun x => (powRun x j).thenDo fun y => opMul w y

theorem basisRhsItem_exact {p n j : ℕ} (h : order n = 2^p) (i : Grid n) :
    (basisRhsItem p n j i).value = rhs (Pi.single i 1) j := by
  rw [rhs_of_single]
  simp only [basisRhsItem, Exec.thenDo, fejerRun_exact h, nodeRun_exact, powRun_exact, opMul, h]

theorem basisRhsItem_cost_le (p n j i : ℕ) :
    (basisRhsItem p n j i).tape.length ≤ 6*p+n*(6*n*i+7)+4*i+j+11 := by
  simp only [basisRhsItem, Exec.thenDo, opMul, nodeRun_cost, powRun_cost, List.length_cons, List.length_nil,
    List.length_append]
  have hh := fejerRun_cost_le p n i
  omega

end
end ColdStartV13.VisitRHSArithmetic
