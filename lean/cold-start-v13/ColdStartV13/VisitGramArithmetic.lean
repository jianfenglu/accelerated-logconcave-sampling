import ColdStartV13.VisitDenseArithmetic

/-!
# Exact Fejér normal equations at the initial table

The Gram block is a Hilbert moment matrix: by polynomial exactness,
the entry (i,j) equals 1/(i+j+1), with no calls to cosine, square-root
weights, or an integration routine. This module builds that block
with counted operations; a factorization/solve is separate.
-/

namespace ColdStartV13.VisitGramArithmetic

open MeasureTheory Finset Polynomial
open Quadrature QuadratureExact QuadratureFit VisitArithmetic VisitDenseArithmetic

noncomputable section

def gram (n i j : ℕ) : ℝ :=
  ∑ k ∈ range (order n+1), fejer n k * (node (order n) k)^i * (node (order n) k)^j

theorem gram_formula {n i j : ℕ} (h : i+j < order n) :
    gram n i j = 1 / ((i:ℝ)+j+1) := by
  let P : ℝ[X] := X^(i+j)
  have hd : P.natDegree < order n :=
    lt_of_le_of_lt (by simp [P]) h
  have he := fejer_exact P hd
  simp only [P, eval_pow, eval_X] at he
  unfold gram
  simp_rw [mul_assoc, ← pow_add]
  rw [he, integral_pow, zero_pow (by omega : (i+j+1) ≠ 0), sub_zero, one_pow]
  push_cast
  rfl

def gramEntryRun (i j : ℕ) : Exec ℝ :=
  (opAdd i j).thenDo fun k => (opAdd k 1).thenDo fun x => opDiv 1 x

theorem gramEntryRun_exact {n i j : ℕ} (h : i+j < order n) :
    (gramEntryRun i j).value = gram n i j := by
  rw [gram_formula h]
  rfl

theorem gramEntryRun_cost (i j : ℕ) : (gramEntryRun i j).tape.length = 3 := rfl

def gramBlock (M : ℕ) : Exec (Array (Array ℝ)) :=
  tabulate (fun i => tabulate (gramEntryRun i) M) M

theorem gramBlock_size (M : ℕ) : (gramBlock M).value.size = M :=
  tabulate_size _ _

theorem gramBlock_exact {n M i j : ℕ} (hM : 2*M-2 < order n) (hi : i < M) (hj : j < M) :
    ((gramBlock M).value[i]?.map (fun row => readCell row j)) = some (gram n i j) := by
  rw [gramBlock, tabulate_get?, ite_eq_left hi]
  change some (readCell (tabulate (gramEntryRun i) M).value j) = _
  rw [tabulate_at _ hj, gramEntryRun_exact (n:=n) (by omega)]

theorem gramBlock_cost (M : ℕ) : (gramBlock M).tape.length = 3*M^2 := by
  simp [gramBlock, tabulate_tape, gramEntryRun_cost]
  ring

/-- The actual right-hand side for the Fejér least-squares fit in the
monomial basis. This proves the Gram block above is the one needed by
the selected fit (not an unrelated moment matrix). -/
def rhs {n : ℕ} (data : Grid n → ℝ) (i : ℕ) : ℝ :=
  ∑ k : Grid n, fejer n k * data k * (node (order n) k)^i

theorem weightedFit_gram_system {n M i : ℕ} (data : Grid n → ℝ) (hi : i < M) :
    ∑ j ∈ range M, gram n i j * (weightedFit n M data).coeff j = rhs data i := by
  let P := weightedFit n M data
  have hm : P ∈ degreeLT ℝ M := weightedFit_mem n M data
  have hd : P.natDegree < M := by
    by_cases hz : P = 0
    · simpa [hz] using (show 0 < M by omega)
    · exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hm)
  have hq : (X:ℝ[X])^i ∈ degreeLT ℝ M := by
    apply mem_degreeLT.mpr
    exact degree_le_natDegree.trans_lt ((WithBot.coe_lt_coe.mpr (by
      exact lt_of_le_of_lt (by simp) hi)))
  have hn := weightedFit_normal data ((X:ℝ[X])^i) hq
  change (∑ k : Grid n, fejer n k * (data k - P.eval (node (order n) k)) *
    ((X:ℝ[X])^i).eval (node (order n) k)) = 0 at hn
  have he (x : ℝ) : P.eval x = ∑ j ∈ range M, P.coeff j * x^j := by
    conv => lhs; rw [as_sum_range_C_mul_X_pow' P hd]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_X, eval_pow]
  simp only [eval_pow, eval_X, mul_sub, sub_mul, sum_sub_distrib] at hn
  have h0 := sub_eq_zero.mp hn
  rw [rhs, h0]
  have gh (j : ℕ) : gram n i j = ∑ k : Grid n,
      fejer n k * (node (order n) k)^i * (node (order n) k)^j :=
    (Fin.sum_univ_eq_sum_range (fun k => fejer n k * (node (order n) k)^i *
      (node (order n) k)^j) _).symm
  simp_rw [gh, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [he, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end
end ColdStartV13.VisitGramArithmetic
