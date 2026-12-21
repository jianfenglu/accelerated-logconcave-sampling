import ColdStartV13.VisitArithmetic

/-!
# Shared, charged dense polynomial construction

All coefficient-generation loops here build arrays rather than leave
closures that recompute earlier data. Each exact real operation produces
its tape entry in the same `Exec` value. Integer loop indices and
stored-value reads are structural; explicit writes can also be charged
as copies without changing the order of the bounds.
-/

namespace ColdStartV13.VisitDenseArithmetic

open Polynomial Polynomial.Chebyshev
open Finset VisitArithmetic VisitCoefficients VisitGrid

noncomputable section

/-- Use already computed cells once when building the next row. -/
def tabulate {α : Type*} (cell : ℕ → Exec α) : ℕ → Exec (Array α)
  | 0 => Exec.pure #[]
  | n+1 =>
    (tabulate cell n).thenDo fun row =>
      (cell n).thenDo fun a => Exec.pure (row.push a)

theorem tabulate_size {α : Type*} (cell : ℕ → Exec α) (n : ℕ) :
    (tabulate cell n).value.size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tabulate, Exec.thenDo, Exec.pure, ih]

theorem tabulate_get? {α : Type*} (cell : ℕ → Exec α) {n : ℕ} (i : ℕ) :
    (tabulate cell n).value[i]? = if i < n then some (cell i).value else none := by
  induction n with
  | zero => simp [tabulate, Exec.pure]
  | succ n ih =>
    simp only [tabulate, Exec.thenDo, Exec.pure, Array.getElem?_push, tabulate_size, ih]
    by_cases hi : i = n
    · simp [hi]
    · by_cases hin : i < n
      · simp [hi, hin, show i < n+1 by omega]
      · simp [hi, hin, show ¬i < n+1 by omega]

theorem tabulate_tape {α : Type*} (cell : ℕ → Exec α) (n : ℕ) :
    (tabulate cell n).tape.length = ∑ i ∈ range n, (cell i).tape.length := by
  induction n with
  | zero => simp [tabulate, Exec.pure]
  | succ n ih =>
    simp only [tabulate, Exec.thenDo, Exec.pure, List.append_nil, List.length_append, ih, sum_range_succ]

theorem tabulate_cost_le {α : Type*} (cell : ℕ → Exec α) (n bound : ℕ)
    (h : ∀ i < n, (cell i).tape.length ≤ bound) :
    (tabulate cell n).tape.length ≤ n*bound := by
  rw [tabulate_tape]
  exact (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq (by simp)

def readCell (u : Array ℝ) (i : ℕ) : ℝ := u[i]?.getD 0

theorem tabulate_at (cell : ℕ → Exec ℝ) {n i : ℕ} (h : i < n) :
    readCell (tabulate cell n).value i = (cell i).value := by
  rw [readCell, tabulate_get?, ite_eq_left h]
  rfl

/-- Matches the first n coefficients. All algorithms using this relation
choose n strictly above the maximum polynomial degree. -/
def Represents (u : Array ℝ) (P : ℝ[X]) (n : ℕ) : Prop :=
  u.size = n ∧ ∀ i < n, readCell u i = P.coeff i

def constant (n : ℕ) (a : ℝ) : Exec (Array ℝ) :=
  tabulate (fun i => Exec.pure (if i=0 then a else 0)) n

theorem constant_correct (n : ℕ) (a : ℝ) : Represents (constant n a).value (C a) n := by
  refine ⟨tabulate_size _ _, fun i hi => ?_⟩
  rw [constant, tabulate_at _ hi]
  simp [Exec.pure, coeff_C]

theorem constant_zero_cost (n : ℕ) (a : ℝ) : (constant n a).tape.length = 0 := by
  simp [constant, tabulate_tape, Exec.pure]

/-- Zero is the previous coefficient at the left boundary. -/
def prev (u : Array ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else readCell u (i-1)

theorem prev_correct {u : Array ℝ} {P : ℝ[X]} {n i : ℕ} (hu : Represents u P n)
    (hi : i < n) : prev u i = (X*P).coeff i := by
  cases i with
  | zero => simp [prev]
  | succ i => simp [prev, coeff_X_mul, hu.2 i (by omega)]

/-- One streamed update by the affine polynomial (a+bX), optionally
subtracting a previous block. The two earlier arrays are reused. -/
def affineCell (a b : ℝ) (u v : Array ℝ) (i : ℕ) : Exec ℝ :=
  (opMul a (readCell u i)).thenDo fun x =>
    (opMul b (prev u i)).thenDo fun y =>
      (opAdd x y).thenDo fun z => opSub z (readCell v i)

def affineUpdate (n : ℕ) (a b : ℝ) (u v : Array ℝ) : Exec (Array ℝ) :=
  tabulate (affineCell a b u v) n

theorem affineUpdate_correct {n : ℕ} (a b : ℝ) {u v : Array ℝ} {P Q : ℝ[X]}
    (hu : Represents u P n) (hv : Represents v Q n) :
    Represents (affineUpdate n a b u v).value ((C a + C b * X)*P - Q) n := by
  refine ⟨tabulate_size _ _, fun i hi => ?_⟩
  rw [affineUpdate, tabulate_at _ hi, add_mul, mul_assoc (C b), coeff_sub, coeff_add,
    coeff_C_mul, coeff_C_mul]
  simp only [affineCell, Exec.thenDo, opMul, opSub, opAdd, hu.2 i hi, hv.2 i hi, prev_correct hu hi]

theorem affineUpdate_cost (n : ℕ) (a b : ℝ) (u v : Array ℝ) :
    (affineUpdate n a b u v).tape.length = 4*n := by
  simp [affineUpdate, tabulate_tape, affineCell, Exec.thenDo, opMul, opSub, opAdd, Nat.mul_comm]

theorem shiftedMode_recurrence (j : ℕ) :
    shiftedModePoly (j+2) = ((C 2 + C (-4)*X)*shiftedModePoly (j+1)) - shiftedModePoly j := by
  unfold shiftedModePoly
  push_cast
  rw [T_add_two, sub_comp, mul_comp, mul_comp, X_comp, ofNat_comp]
  have h₂ : C (2:ℝ) = (2:ℝ[X]) := map_ofNat Polynomial.C 2
  have h₄ : C (-4:ℝ) = (-4:ℝ[X]) := by rw [map_neg, map_ofNat]
  rw [h₂, h₄]
  ring

/-- Keep just two consecutive modes, so no subtrees of earlier arithmetic
are recomputed. The invariant is exact for all n stored coefficients,
irrespective of the truncation length. -/
def modeBlocks (n : ℕ) : ℕ → Exec (Array ℝ × Array ℝ)
  | 0 => (constant n 1).thenDo fun one =>
      (tabulate (fun i => Exec.pure (if i=0 then 1 else if i=1 then -2 else 0)) n).thenDo fun x =>
        Exec.pure (one,x)
  | j+1 => (modeBlocks n j).thenDo fun uv =>
      (affineUpdate n 2 (-4) uv.2 uv.1).thenDo fun v => Exec.pure (uv.2,v)

theorem modeBlocks_correct (n j : ℕ) :
    Represents (modeBlocks n j).value.1 (shiftedModePoly j) n ∧
    Represents (modeBlocks n j).value.2 (shiftedModePoly (j+1)) n := by
  induction j with
  | zero =>
    constructor
    · simpa [modeBlocks, shiftedModePoly, Exec.thenDo, Exec.pure] using constant_correct n 1
    · refine ⟨tabulate_size _ _, fun i hi => ?_⟩
      change readCell (tabulate (fun i => Exec.pure (if i=0 then 1 else if i=1 then -2 else 0)) n).value i =
        (shiftedModePoly 1).coeff i
      rw [tabulate_at _ hi]
      simp only [Exec.pure, shiftedModePoly]
      norm_num
      rw [coeff_one, coeff_X]
      by_cases hi0 : i=0 <;> by_cases hi1 : i=1 <;> simp_all [eq_comm]
  | succ j ih =>
    exact ⟨ih.2, shiftedMode_recurrence j ▸ affineUpdate_correct 2 (-4) ih.2 ih.1⟩

theorem modeBlocks_cost (n j : ℕ) : (modeBlocks n j).tape.length = 4*n*j := by
  induction j with
  | zero => simp [modeBlocks, Exec.thenDo, Exec.pure, constant_zero_cost, tabulate_tape]
  | succ j ih => simp [modeBlocks, Exec.thenDo, Exec.pure, affineUpdate_cost, ih, Nat.mul_succ]

/-- Include the earlier integration tape, so a mode integral is an actual
complete scalar computation, not a callback from polynomial coefficients. -/
def modalPrimitive (n j : ℕ) (v : ℝ) : Exec ℝ :=
  (modeBlocks n j).thenDo fun uv =>
    (integLoop (readCell uv.1) v n).thenDo fun z => Exec.pure z.1

theorem modalPrimitive_exact {n j : ℕ} (h : j < n) (v : ℝ) :
    (modalPrimitive n j v).value = moments (fun _ => 1) v j := by
  have hm := (modeBlocks_correct n j).1
  change (integLoop (readCell (modeBlocks n j).value.1) v n).value.1 = _
  rw [integLoop_exact]
  have hsum : (∑ q ∈ range n, readCell (modeBlocks n j).value.1 q * v^(q+1)/(q+1:ℕ)) =
      integPolynomial (shiftedModePoly j) n v := by
    apply sum_congr rfl fun q hq => ?_
    rw [hm.2 q (mem_range.mp hq)]
  rw [hsum, integPolynomial_exact _ (lt_of_le_of_lt (shiftedMode_degree j) h)]
  simp [moments, shiftedMode_eval]

theorem modalPrimitive_cost (n j : ℕ) (v : ℝ) :
    (modalPrimitive n j v).tape.length = 4*n*(j+1) := by
  simp [modalPrimitive, Exec.thenDo, Exec.pure, integLoop_cost, modeBlocks_cost, Nat.mul_succ]

/-- Integer exponentiation of an affine polynomial by coefficient shifts. -/
def affinePower (n : ℕ) (a b : ℝ) : ℕ → Exec (Array ℝ)
  | 0 => constant n 1
  | j+1 => (affinePower n a b j).thenDo fun u =>
      (constant n 0).thenDo fun z => affineUpdate n a b u z

theorem affinePower_correct (n j : ℕ) (a b : ℝ) :
    Represents (affinePower n a b j).value ((C a+C b*X)^j) n := by
  induction j with
  | zero => simpa [affinePower] using constant_correct n 1
  | succ j ih =>
    have h := affineUpdate_correct a b ih (constant_correct n 0)
    simpa [affinePower, Exec.thenDo, map_zero, sub_zero, pow_succ', Nat.succ_eq_add_one] using h

theorem affinePower_cost (n j : ℕ) (a b : ℝ) :
    (affinePower n a b j).tape.length = 4*n*j := by
  induction j with
  | zero => simp [affinePower, constant_zero_cost]
  | succ j ih => simp [affinePower, Exec.thenDo, affineUpdate_cost, constant_zero_cost, ih, Nat.mul_succ]

def scaleBlock (n : ℕ) (a : ℝ) (u : Array ℝ) : Exec (Array ℝ) :=
  tabulate (fun i => opMul a (readCell u i)) n

theorem scaleBlock_correct {n : ℕ} (a : ℝ) {u : Array ℝ} {P : ℝ[X]}
    (h : Represents u P n) :
    Represents (scaleBlock n a u).value (C a*P) n := by
  refine ⟨tabulate_size _ _, fun i hi => ?_⟩
  rw [scaleBlock, tabulate_at _ hi, coeff_C_mul, ← h.2 i hi]
  rfl

theorem scaleBlock_cost (n : ℕ) (a : ℝ) (u : Array ℝ) :
    (scaleBlock n a u).tape.length = n := by
  simp [scaleBlock, tabulate_tape, opMul]

def rootRun (x : ℝ) : ℕ → Exec ℝ
  | 0 => Exec.pure x
  | p+1 => (rootRun x p).thenDo opSqrt

theorem rootRun_exact (x : ℝ) (p : ℕ) : (rootRun x p).value = root p x := by
  induction p with
  | zero => rfl
  | succ p ih => simp [rootRun, Exec.thenDo, opSqrt, root, ih]

theorem rootRun_cost (x : ℝ) (p : ℕ) : (rootRun x p).tape.length = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [rootRun, Exec.thenDo, opSqrt, ih]

def alphaRun (p : ℕ) (R : ℝ) : Exec ℝ :=
  (opMul R R).thenDo fun sq =>
    (opSub 1 sq).thenDo fun b =>
      (opSqrt b).thenDo fun t =>
        (opSub 1 t).thenDo fun y =>
          (rootRun y p).thenDo fun z => opSub 1 z

theorem alphaRun_exact (p : ℕ) (R : ℝ) : (alphaRun p R).value = alpha p R := by
  simp only [alphaRun, alpha, Exec.thenDo, opMul, opSub, opSqrt, rootRun_exact, VisitShift.endpoint, pow_two]

theorem alphaRun_cost (p : ℕ) (R : ℝ) : (alphaRun p R).tape.length = p+5 := by
  simp [alphaRun, Exec.thenDo, opMul, opSub, opSqrt, rootRun_cost]

def weightBlock (n p : ℕ) (R : ℝ) : Exec (Array ℝ) :=
  (alphaRun p R).thenDo fun a =>
    (opSub 0 a).thenDo fun b =>
      (affinePower n 1 b (2^p-1)).thenDo fun u =>
        (opMul (2^p:ℕ) a).thenDo fun c => scaleBlock n c u

theorem weightBlock_correct (n p : ℕ) (R : ℝ) :
    Represents (weightBlock n p R).value (weightPoly p R) n := by
  have h := scaleBlock_correct ((2^p:ℕ)*alpha p R)
    (affinePower_correct n (2^p-1) 1 (-alpha p R))
  simpa [weightBlock, Exec.thenDo, opMul, opSub, alphaRun_exact, weightPoly, sub_eq_add_neg] using h

theorem weightBlock_cost (n p : ℕ) (R : ℝ) :
    (weightBlock n p R).tape.length = (p+7) + (4*n*(2^p-1)+n) := by
  simp [weightBlock, Exec.thenDo, opMul, opSub, alphaRun_cost, affinePower_cost, scaleBlock_cost]
  omega

/-- Dense convolution with only the terms contributing to coefficient i. -/
def convolutionCell (u v : Array ℝ) (i : ℕ) : ℕ → Exec ℝ
  | 0 => Exec.pure 0
  | k+1 => (convolutionCell u v i k).thenDo fun s =>
      (opMul (readCell u k) (readCell v (i-k))).thenDo fun x => opAdd s x

theorem convolutionCell_exact (u v : Array ℝ) (i k : ℕ) :
    (convolutionCell u v i k).value =
      ∑ j ∈ range k, readCell u j * readCell v (i-j) := by
  induction k with
  | zero => simp [convolutionCell, Exec.pure]
  | succ k ih =>
    simp [convolutionCell, Exec.thenDo, opMul, opAdd, ih, sum_range_succ]

theorem convolutionCell_cost (u v : Array ℝ) (i k : ℕ) :
    (convolutionCell u v i k).tape.length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [convolutionCell, Exec.thenDo, opMul, opAdd, ih, Nat.mul_succ]

def convolution (n : ℕ) (u v : Array ℝ) : Exec (Array ℝ) :=
  tabulate (fun i => convolutionCell u v i (i+1)) n

theorem convolution_correct {n : ℕ} {u v : Array ℝ} {P Q : ℝ[X]}
    (hu : Represents u P n) (hv : Represents v Q n) :
    Represents (convolution n u v).value (P*Q) n := by
  refine ⟨tabulate_size _ _, fun i hi => ?_⟩
  rw [convolution, tabulate_at _ hi, convolutionCell_exact, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun j hj => by
    have hj' := mem_range.mp hj
    rw [hu.2 j (by omega), hv.2 (i-j) (by omega)]

theorem convolution_cost_le (n : ℕ) (u v : Array ℝ) :
    (convolution n u v).tape.length ≤ 2*n^2 := by
  have ht := tabulate_cost_le (fun i => convolutionCell u v i (i+1)) n (2*n)
    (fun i hi => by rw [convolutionCell_cost]; omega)
  exact ht.trans_eq (by ring)

/-- The actual numerical primitive for each graded interpolation mode.
Run all three loops and then integrate the resulting stored coefficients. -/
def gradedPrimitive (p j : ℕ) (R v : ℝ) : Exec ℝ :=
  let n := 2^p+j
  (weightBlock n p R).thenDo fun rw =>
    (modeBlocks n j).thenDo fun uv =>
      (convolution n rw uv.1).thenDo fun a =>
        (integLoop (readCell a) v n).thenDo fun out => Exec.pure out.1

theorem gradedPrimitive_exact (p j : ℕ) (R v : ℝ) :
    (gradedPrimitive p j R v).value = moments (gradeWeight p R) v j := by
  let n := 2^p+j
  have h := convolution_correct (weightBlock_correct n p R) (modeBlocks_correct n j).1
  change (integLoop (readCell (convolution n (weightBlock n p R).value
      (modeBlocks n j).value.1).value) v n).value.1 = _
  rw [integLoop_exact, graded_moments_coeff]
  unfold integPolynomial
  change (∑ q ∈ range n, readCell (convolution n (weightBlock n p R).value
    (modeBlocks n j).value.1).value q * v^(q+1)/(q+1:ℕ)) =
    ∑ q ∈ range n, (weightPoly p R * shiftedModePoly j).coeff q * v^(q+1)/(q+1:ℕ)
  apply sum_congr rfl fun q hq => ?_
  rw [h.2 q (mem_range.mp hq)]

theorem gradedPrimitive_cost_le (p j : ℕ) (R v : ℝ) :
    let n := 2^p+j
    (gradedPrimitive p j R v).tape.length ≤
      p+7 + 4*n*(2^p-1) + 4*n*j + 2*n^2 + 5*n := by
  intro n
  simp only [gradedPrimitive, Exec.thenDo, Exec.pure, List.append_nil, List.length_append,
    integLoop_cost, modeBlocks_cost, weightBlock_cost]
  have h := convolution_cost_le n (weightBlock n p R).value (modeBlocks n j).value.1
  dsimp only [n] at h ⊢
  omega

end
end ColdStartV13.VisitDenseArithmetic
