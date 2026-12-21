import ColdStartV13.VisitRHSArithmetic

/-!
# Exact no-pivot solution of the Fejér normal equations

The Gram matrix is Hilbert, a Cauchy matrix. For candidate coefficients
a_j, multiply their rational transform by the common denominator
Q(t)=∏_j(t+j+1). Its numerator is degree < M. Its M values at the
nonnegative integer interpolation nodes are Q(i)b_i. Evaluating
this interpolant at the negative poles −j−1 and removing the
(nonzero) product of all other factors recovers a_j exactly.
-/

namespace ColdStartV13.VisitHilbertSolve

open Finset Polynomial
open Quadrature QuadratureFit VisitArithmetic VisitDenseArithmetic VisitRuleArithmetic
open VisitGramArithmetic VisitRHSArithmetic

noncomputable section

def lin (i : ℕ) : ℝ[X] := X + C ((i:ℝ)+1)
def den (M : ℕ) : ℝ[X] := ∏ i ∈ range M, lin i
def tailDen (M j : ℕ) : ℝ[X] := ∏ i ∈ (range M).erase j, lin i
def numerator (M : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range M, C (a j) * tailDen M j

def pole (j : ℕ) : ℝ := -(j:ℝ)-1

theorem lin_eval (i : ℕ) (x : ℝ) : (lin i).eval x = x+i+1 := by
  simp [lin, add_assoc]

theorem den_eval (M : ℕ) (x : ℝ) : (den M).eval x = ∏ i ∈ range M, (x+i+1) := by
  simp only [den, eval_prod, lin_eval]

theorem tailDen_eval (M j : ℕ) (x : ℝ) :
    (tailDen M j).eval x = ∏ i ∈ (range M).erase j, (x+i+1) := by
  simp only [tailDen, eval_prod, lin_eval]

theorem tailDen_div {M j : ℕ} (hj : j < M) (i : ℕ) :
    (tailDen M j).eval (i:ℝ) = (den M).eval (i:ℝ) / ((i:ℝ)+j+1) := by
  rw [tailDen_eval, den_eval]
  rw [← mul_prod_erase (range M) (fun k => ((i:ℝ)+k+1)) (mem_range.mpr hj)]
  have hp : (0:ℝ) < (i:ℝ)+j+1 := by positivity
  field_simp

theorem tailDen_pole_nonzero (M j : ℕ) : (tailDen M j).eval (pole j) ≠ 0 := by
  rw [tailDen_eval, prod_ne_zero_iff]
  intro i hi he
  have hh : i ≠ j := (mem_erase.mp hi).1
  apply hh
  have h : (i:ℝ) = j := by unfold pole at he; linarith
  exact_mod_cast h

theorem numerator_pole {M j : ℕ} (hj : j < M) (a : ℕ → ℝ) :
    (numerator M a).eval (pole j) = a j*(tailDen M j).eval (pole j) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C]
  rw [sum_eq_single j]
  · intro k _ hk
    rw [tailDen_eval]
    rw [prod_eq_zero (i:=j) (mem_erase.mpr ⟨hk.symm, mem_range.mpr hj⟩)
      (by unfold pole; ring), mul_zero]
  · simp [mem_range.mpr hj]

theorem numerator_degree {M : ℕ} (hM : 0 < M) (a : ℕ → ℝ) :
    (numerator M a).natDegree < M := by
  unfold numerator
  apply lt_of_le_of_lt _ (show M-1 < M by omega)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  unfold tailDen
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ (range M).erase j, 1 := sum_le_sum fun i _ => by
      unfold lin
      exact (natDegree_add_le _ _).trans (by simp)
    _ = M-1 := by simp [Finset.card_erase_of_mem hj]

def lagPoly (M i : ℕ) : ℝ[X] :=
  ∏ k ∈ (range M).erase i, C (((i:ℝ)-k)⁻¹) * (X-C (k:ℝ))

def lagValue (M i : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ (range M).erase i, (x-k)/((i:ℝ)-k)

theorem lagPoly_eval (M i : ℕ) (x : ℝ) : (lagPoly M i).eval x = lagValue M i x := by
  simp only [lagPoly, lagValue, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact prod_congr rfl fun _ _ => by ring

theorem lagPoly_eval_self (M i : ℕ) : (lagPoly M i).eval (i:ℝ) = 1 := by
  rw [lagPoly_eval]
  apply prod_eq_one
  intro k hk
  apply div_self
  intro hh
  have he := sub_eq_zero.mp hh
  exact (mem_erase.mp hk).1 (by exact_mod_cast he.symm)

theorem lagPoly_eval_other {M i j : ℕ} (hj : j < M) (hne : j ≠ i) :
    (lagPoly M i).eval (j:ℝ) = 0 := by
  rw [lagPoly_eval]
  exact prod_eq_zero (i:=j) (mem_erase.mpr ⟨hne,mem_range.mpr hj⟩)
    (by rw [sub_self, zero_div])

theorem lagPoly_degree {M i : ℕ} (hi : i < M) : (lagPoly M i).natDegree ≤ M-1 := by
  unfold lagPoly
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ k ∈ (range M).erase i, 1 := sum_le_sum fun _ _ => by
      apply natDegree_mul_le.trans
      simp only [natDegree_C, zero_add]
      exact (natDegree_sub_le _ _).trans (by simp)
    _ = _ := by simp [Finset.card_erase_of_mem (mem_range.mpr hi)]

def lagInterpolate (M : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range M, C (b i) * lagPoly M i

theorem lagInterpolate_eval_node {M i : ℕ} (hi : i < M) (b : ℕ → ℝ) :
    (lagInterpolate M b).eval (i:ℝ) = b i := by
  simp only [lagInterpolate, eval_finsetSum, eval_mul, eval_C]
  rw [sum_eq_single i]
  · rw [lagPoly_eval_self, mul_one]
  · intro k _ hk
    rw [lagPoly_eval_other hi hk.symm, mul_zero]
  · simp [mem_range.mpr hi]

theorem lagInterpolate_degree {M : ℕ} (hm : 0 < M) (b : ℕ → ℝ) :
    (lagInterpolate M b).natDegree < M := by
  unfold lagInterpolate
  apply lt_of_le_of_lt _ (show M-1 < M by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  simp only [natDegree_C, zero_add]
  exact lagPoly_degree (mem_range.mp hi)

theorem numerator_from_nodes {M : ℕ} (hm : 0 < M) (a b : ℕ → ℝ)
    (h : ∀ i < M, ∑ j ∈ range M, a j/((i:ℝ)+j+1) = b i) :
    numerator M a = lagInterpolate M (fun i => (den M).eval (i:ℝ) * b i) := by
  let P := numerator M a
  let Q := lagInterpolate M (fun i => (den M).eval (i:ℝ) * b i)
  change P = Q
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun i : Fin M => (i.val:ℝ))
  · intro i j h
    apply Fin.ext
    change (i.val:ℝ) = (j.val:ℝ) at h
    exact_mod_cast h
  · intro i
    rw [eval_sub, sub_eq_zero]
    unfold Q
    rw [lagInterpolate_eval_node i.isLt]
    unfold P numerator
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [← h i.val i.isLt, mul_sum]
    exact sum_congr rfl fun j hj => by
      rw [tailDen_div (mem_range.mp hj)]
      ring
  · simp only [Fintype.card_fin]
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (numerator_degree hm a) (lagInterpolate_degree hm _))

def solveEntry (M j : ℕ) (b : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range M, (den M).eval (i:ℝ) * b i * lagValue M i (pole j)) /
    (tailDen M j).eval (pole j)

theorem solveEntry_correct {M j : ℕ} (hj : j < M) (a b : ℕ → ℝ)
    (h : ∀ i < M, ∑ k ∈ range M, a k/((i:ℝ)+k+1) = b i) :
    solveEntry M j b = a j := by
  have he := congrArg (eval (pole j)) (numerator_from_nodes (by omega) a b h)
  rw [numerator_pole hj] at he
  simp only [lagInterpolate, eval_finsetSum, eval_mul, eval_C, lagPoly_eval] at he
  rw [solveEntry, ← he, mul_div_cancel_right₀ _ (tailDen_pole_nonzero M j)]

theorem fit_solveEntry {n M j : ℕ} (hM : 2*M-2 < order n) (hj : j < M) (data : Grid n → ℝ) :
    solveEntry M j (rhs data) = (weightedFit n M data).coeff j := by
  apply solveEntry_correct hj (fun i => (weightedFit n M data).coeff i) (rhs data)
  intro i hi
  rw [← weightedFit_gram_system data hi]
  apply sum_congr rfl
  intro k hk
  rw [gram_formula (by have hh := mem_range.mp hk; omega)]
  ring

def prodRun (term : ℕ → Exec ℝ) : ℕ → Exec ℝ
  | 0 => Exec.pure 1
  | n+1 => (prodRun term n).thenDo fun z =>
      (term n).thenDo fun w => opMul z w

theorem prodRun_exact (term : ℕ → Exec ℝ) (n : ℕ) :
    (prodRun term n).value = ∏ i ∈ range n, (term i).value := by
  induction n with
  | zero => simp [prodRun, Exec.pure]
  | succ n ih => simp [prodRun, Exec.thenDo, opMul, ih, prod_range_succ]

theorem prodRun_cost_le (term : ℕ → Exec ℝ) (n bound : ℕ)
    (h : ∀ i < n, (term i).tape.length ≤ bound) :
    (prodRun term n).tape.length ≤ n*(bound+1) := by
  induction n with
  | zero => simp [prodRun, Exec.pure]
  | succ n ih =>
    simp only [prodRun, Exec.thenDo, opMul, List.length_append, List.length_cons, List.length_nil,
      Nat.succ_mul]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

def optionalFactor (skip i : ℕ) (factor : ℕ → Exec ℝ) : Exec ℝ :=
  (compareEq i skip).thenDo fun ignore => if ignore then Exec.pure 1 else factor i

theorem optionalFactor_cost_le (skip i : ℕ) (factor : ℕ → Exec ℝ) :
    (optionalFactor skip i factor).tape.length ≤ 1+(factor i).tape.length := by
  simp only [optionalFactor, compareEq, Exec.thenDo, List.length_append, List.length_cons,
    List.length_nil, decide_eq_true_eq]
  split <;> simp [Exec.pure]

theorem optionalProdRun_exact (M skip : ℕ) (factor : ℕ → Exec ℝ) :
    (prodRun (fun i => optionalFactor skip i factor) M).value =
      ∏ i ∈ (range M).erase skip, (factor i).value := by
  rw [prodRun_exact]
  simp only [optionalFactor, Exec.thenDo, compareEq, decide_eq_true_eq, Exec.pure]
  symm
  calc
    _ = ∏ i ∈ (range M).erase skip, (if i=skip then Exec.pure 1 else factor i).value := by
      exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
    _ = _ := by
      apply prod_subset (erase_subset _ _)
      intro i hi he
      have hh : i = skip := by by_contra hn; exact he (mem_erase.mpr ⟨hn,hi⟩)
      rw [hh, ite_eq_left rfl]
      rfl

def denFactor (x : ℝ) (i : ℕ) : Exec ℝ :=
  (opAdd x i).thenDo fun t => opAdd t 1

def denRun (M : ℕ) (x : ℝ) : Exec ℝ :=
  prodRun (denFactor x) M

def tailDenRun (M j : ℕ) (x : ℝ) : Exec ℝ :=
  prodRun (fun i => optionalFactor j i (denFactor x)) M

theorem denRun_exact (M : ℕ) (x : ℝ) : (denRun M x).value = (den M).eval x := by
  rw [denRun, prodRun_exact, den_eval]
  rfl

theorem tailDenRun_exact (M j : ℕ) (x : ℝ) :
    (tailDenRun M j x).value = (tailDen M j).eval x := by
  rw [tailDenRun, optionalProdRun_exact, tailDen_eval]
  rfl

theorem denRun_cost_le (M : ℕ) (x : ℝ) : (denRun M x).tape.length ≤ 3*M :=
  (prodRun_cost_le (denFactor x) M 2 (fun _ _ => le_rfl)).trans_eq (by ring)

theorem tailDenRun_cost_le (M j : ℕ) (x : ℝ) : (tailDenRun M j x).tape.length ≤ 4*M :=
  (prodRun_cost_le _ M 3 (fun i _ => optionalFactor_cost_le j i (denFactor x))).trans_eq (by ring)

def lagFactor (x : ℝ) (i k : ℕ) : Exec ℝ :=
  (opSub x k).thenDo fun y =>
    (opSub i k).thenDo fun z => opDiv y z

def lagRun (M i : ℕ) (x : ℝ) : Exec ℝ :=
  prodRun (fun k => optionalFactor i k (lagFactor x i)) M

theorem lagRun_exact (M i : ℕ) (x : ℝ) : (lagRun M i x).value = lagValue M i x := by
  rw [lagRun, optionalProdRun_exact, lagValue]
  rfl

theorem lagRun_cost_le (M i : ℕ) (x : ℝ) : (lagRun M i x).tape.length ≤ 5*M :=
  (prodRun_cost_le _ M 4 (fun k _ => optionalFactor_cost_le i k (lagFactor x i))).trans_eq (by ring)

/-- Input b is an already assembled coefficient-vector right hand side.
Its read costs are charged separately by VisitRHSArithmetic. The coded
loop uses no assumed matrix inversion or pivot-selection primitive. -/
def solveEntryRun (M j : ℕ) (b : ℕ → ℝ) : Exec ℝ :=
  (opSub 0 j).thenDo fun y =>
    (opSub y 1).thenDo fun x =>
      (sumRun (fun i => (denRun M i).thenDo fun q =>
        (lagRun M i x).thenDo fun lag =>
          (opMul q (b i)).thenDo fun w => opMul w lag) M).thenDo fun a =>
            (tailDenRun M j x).thenDo fun d => opDiv a d

theorem solveEntryRun_exact (M j : ℕ) (b : ℕ → ℝ) :
    (solveEntryRun M j b).value = solveEntry M j b := by
  simp only [solveEntryRun, Exec.thenDo, opSub, opMul, opDiv, zero_sub, sumRun_exact, denRun_exact,
    lagRun_exact, tailDenRun_exact, solveEntry, pole]

theorem solveEntryRun_cost_le (M j : ℕ) (b : ℕ → ℝ) :
    (solveEntryRun M j b).tape.length ≤ M*(8*M+3)+4*M+3 := by
  simp only [solveEntryRun, Exec.thenDo, opSub, opDiv, List.length_append, List.length_cons, List.length_nil,
    zero_sub]
  let term (i : ℕ) := (denRun M i).thenDo fun q =>
        (lagRun M i (pole j)).thenDo fun lag => (opMul q (b i)).thenDo fun w => opMul w lag
  have ht := sumRun_cost_le term M (8*M+2) (fun i _ => by
    simp only [term, Exec.thenDo, opMul, List.length_append, List.length_cons, List.length_nil]
    have hq := denRun_cost_le M i
    have hl := lagRun_cost_le M i (pole j)
    omega)
  have he : (8*M+2+1) = 8*M+3 := by omega
  rw [he] at ht
  have hh := tailDenRun_cost_le M j (pole j)
  change 1 + (1 + ((sumRun term M).tape.length +
    ((tailDenRun M j (pole j)).tape.length+1))) ≤ _
  omega

/-- Compute the entire exact coefficient vector of the chosen initial
fit, from its precomputed RHS. The argument b has an explicit domain. -/
def fitSolveRun (M : ℕ) (b : ℕ → ℝ) : Exec (Array ℝ) :=
  tabulate (fun j => solveEntryRun M j b) M

theorem fitSolveRun_exact {n M : ℕ} (hM : 2*M-2 < order n) (data : Grid n → ℝ) :
    Represents (fitSolveRun M (rhs data)).value (weightedFit n M data) M := by
  refine ⟨tabulate_size _ _, fun j hj => ?_⟩
  rw [fitSolveRun, tabulate_at _ hj, solveEntryRun_exact, fit_solveEntry hM hj]

theorem fitSolveRun_cost_le (M : ℕ) (b : ℕ → ℝ) :
    (fitSolveRun M b).tape.length ≤ M*(M*(8*M+3)+4*M+3) :=
  tabulate_cost_le _ _ _ fun j _ => solveEntryRun_cost_le M j b

theorem solveEntry_congr {M j : ℕ} (b b' : ℕ → ℝ) (h : ∀ i < M, b i = b' i) :
    solveEntry M j b = solveEntry M j b' := by
  unfold solveEntry
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def basisRhsRun (p n M i : ℕ) : Exec (Array ℝ) :=
  tabulate (fun j => basisRhsItem p n j i) M

theorem basisRhsRun_exact {p n M j : ℕ} (he : order n = 2^p) (hj : j < M) (i : Grid n) :
    readCell (basisRhsRun p n M i).value j = rhs (Pi.single i 1) j := by
  rw [basisRhsRun, tabulate_at _ hj]
  exact basisRhsItem_exact he i

theorem basisRhsRun_cost_le (p n M i : ℕ) :
    (basisRhsRun p n M i).tape.length ≤ M*(6*p+n*(6*n*i+7)+4*i+M+11) := by
  apply tabulate_cost_le
  intro j hj
  exact (basisRhsItem_cost_le p n j i).trans (by omega)

def basisFitRun (p n M i : ℕ) : Exec (Array ℝ) :=
  (basisRhsRun p n M i).thenDo fun b => fitSolveRun M (readCell b)

theorem basisFitRun_exact {p n M : ℕ} (he : order n = 2^p)
    (hM : 2*M-2 < order n) (i : Grid n) :
    Represents (basisFitRun p n M i).value (weightedFit n M (Pi.single i 1)) M := by
  refine ⟨tabulate_size _ _, fun j hj => ?_⟩
  change readCell (tabulate (fun j => solveEntryRun M j (readCell (basisRhsRun p n M i).value)) M).value j = _
  rw [tabulate_at _ hj, solveEntryRun_exact]
  exact (solveEntry_congr _ _ (fun k hk => basisRhsRun_exact he hk i)).trans
    (fit_solveEntry hM hj _)

theorem basisFitRun_cost_le (p n M i : ℕ) :
    (basisFitRun p n M i).tape.length ≤
      M*(6*p+n*(6*n*i+7)+4*i+M+11) + M*(M*(8*M+3)+4*M+3) := by
  simp only [basisFitRun, Exec.thenDo, List.length_append]
  exact add_le_add (basisRhsRun_cost_le p n M i) (fitSolveRun_cost_le M _)

/-- This completes a scalar initial affine coefficient, from basis
data through counted exact Gram solve and polynomial integration. -/
def initialCoeffRun (p n M i : ℕ) (v : ℝ) : Exec ℝ :=
  (basisFitRun p n M i).thenDo fun a =>
    (integLoop (readCell a) v M).thenDo fun y =>
      (opDiv v 4).thenDo fun c =>
        (opSub 0 c).thenDo fun w => opMul w y.1

theorem initialCoeffRun_exact {p n M : ℕ} (he : order n = 2^p)
    (hM : 2*M-2 < order n) (hn : 0 < M) (i : Grid n) (v : ℝ) :
    (initialCoeffRun p n M i v).value = InitialRow.coeff n M v i := by
  have h := basisFitRun_exact he hM i
  let P := weightedFit n M (Pi.single i 1)
  have hm : P ∈ degreeLT ℝ M := weightedFit_mem n M _
  have hd : P.natDegree < M := by
    by_cases hz : P = 0
    · simpa [hz] using hn
    · exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hm)
  have hv : (integLoop (readCell (basisFitRun p n M i).value) v M).value.1 =
      integPolynomial P M v := by
    rw [integLoop_exact]
    unfold integPolynomial
    change (∑ k ∈ range M, readCell (basisFitRun p n M i).value k * v^(k+1)/(k+1:ℕ)) =
      ∑ k ∈ range M, P.coeff k * v^(k+1)/(k+1:ℕ)
    apply sum_congr rfl fun k hk => ?_
    rw [h.2 k (mem_range.mp hk)]
  simp only [initialCoeffRun, Exec.thenDo, opDiv, opSub, opMul, zero_sub, hv,
    integPolynomial_exact _ hd, InitialRow.coeff, P]

theorem initialCoeffRun_cost_le (p n M i : ℕ) (v : ℝ) :
    (initialCoeffRun p n M i v).tape.length ≤
      M*(6*p+n*(6*n*i+7)+4*i+M+11) + M*(M*(8*M+3)+4*M+3) + 4*M+3 := by
  simp only [initialCoeffRun, Exec.thenDo, opDiv, opSub, opMul, integLoop_cost, List.length_append,
    List.length_cons, List.length_nil]
  have hb := basisFitRun_cost_le p n M i
  omega

end
end ColdStartV13.VisitHilbertSolve
