import ColdStartV13.VisitDenseArithmetic

/-!
# Exact arithmetic for the dyadic Fejér and Clenshaw–Curtis weights

The oscillatory term uses Chebyshev recurrence on the already computed
base cosine; no trigonometric evaluation is counted as a primitive.
-/

namespace ColdStartV13.VisitRuleArithmetic

open Real Finset Polynomial Polynomial.Chebyshev
open Quadrature VisitArithmetic VisitDenseArithmetic

noncomputable section

def sumRun (term : ℕ → Exec ℝ) : ℕ → Exec ℝ
  | 0 => Exec.pure 0
  | n+1 => (sumRun term n).thenDo fun z =>
      (term n).thenDo fun f => opAdd z f

theorem sumRun_exact (term : ℕ → Exec ℝ) (n : ℕ) :
    (sumRun term n).value = ∑ i ∈ range n, (term i).value := by
  induction n with
  | zero => simp [sumRun, Exec.pure]
  | succ n ih => simp [sumRun, Exec.thenDo, opAdd, ih, sum_range_succ]

theorem sumRun_count (term : ℕ → Exec ℝ) (n : ℕ) :
    (sumRun term n).tape.length = n + ∑ i ∈ range n, (term i).tape.length := by
  induction n with
  | zero => simp [sumRun, Exec.pure]
  | succ n ih => simp [sumRun, Exec.thenDo, opAdd, ih, sum_range_succ]; omega

theorem sumRun_cost_le (term : ℕ → Exec ℝ) (n bound : ℕ)
    (h : ∀ i < n, (term i).tape.length ≤ bound) :
    (sumRun term n).tape.length ≤ n*(bound+1) := by
  rw [sumRun_count, Nat.mul_add, mul_one]
  have ht := (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq
    (show (∑ _i ∈ range n, bound) = n*bound by simp)
  omega

def powRun (x : ℝ) : ℕ → Exec ℝ
  | 0 => Exec.pure 1
  | n+1 => (powRun x n).thenDo fun y => opMul y x

theorem powRun_exact (x : ℝ) (n : ℕ) : (powRun x n).value = x^n := by
  induction n with
  | zero => simp [powRun, Exec.pure]
  | succ n ih => simp [powRun, Exec.thenDo, opMul, ih, pow_succ]

theorem powRun_cost (x : ℝ) (n : ℕ) : (powRun x n).tape.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powRun, Exec.thenDo, opMul, ih]

def compareEq (x y : ℕ) : Exec Bool := ⟨decide (x=y), [.compare]⟩

def endpointRun (n i : ℕ) : Exec ℝ :=
  (compareEq i 0).thenDo fun l =>
    (compareEq i n).thenDo fun r =>
      Exec.pure (if l || r then 1/2 else 1)

theorem endpointRun_exact (n i : ℕ) : (endpointRun n i).value = endpointFactor n i := by
  simp [endpointRun, compareEq, Exec.thenDo, Exec.pure, endpointFactor]

theorem endpointRun_cost (n i : ℕ) : (endpointRun n i).tape.length = 2 := rfl

def ampRun (j : ℕ) : Exec ℝ :=
  (opAdd j 1).thenDo fun u =>
    (opMul u u).thenDo fun v =>
      (opMul 4 v).thenDo fun w =>
        (opSub w 1).thenDo fun d => opDiv 2 d

theorem ampRun_exact (j : ℕ) : (ampRun j).value = amp j := by
  simp only [ampRun, Exec.thenDo, opAdd, opMul, opSub, opDiv, amp, pow_two]

theorem ampRun_cost (j : ℕ) : (ampRun j).tape.length = 5 := rfl

/-- Compute a cos mode at a dyadic node using the same base cosine
for every term of a rule weight. -/
def oscRun (i n : ℕ) (base : ℝ) : Exec ℝ :=
  sumRun (fun j =>
    (ampRun j).thenDo fun a =>
      (chebPairRun base (2*(j+1)*i)).thenDo fun y => opMul a y.1) n

theorem oscRun_exact (p i n : ℕ) :
    (oscRun i n (halfAngle p)).value = oscillation n (2^p) i := by
  rw [oscRun, sumRun_exact, oscillation]
  apply sum_congr rfl
  intro j _
  simp only [Exec.thenDo, ampRun_exact, chebPairRun_exact, chebPair_exact, halfAngle_exact, opMul, T_real_cos]
  push_cast
  congr 2
  unfold angle
  push_cast
  ring

theorem oscRun_cost_le (i n : ℕ) (base : ℝ) :
    (oscRun i n base).tape.length ≤ n*(6*n*i+7) := by
  unfold oscRun
  apply (sumRun_cost_le _ n (6*n*i+6) ?_).trans_eq (by ring)
  intro j hj
  simp only [Exec.thenDo, opMul, List.length_append, ampRun_cost, chebPairRun_cost, List.length_cons,
    List.length_nil]
  have hm : 6*(j+1)*i ≤ 6*n*i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  nlinarith only [hm]

def ruleWeightRun (p m i : ℕ) (D : ℝ) : Exec ℝ :=
  (halfAngleRun p).thenDo fun base =>
    (oscRun i m base).thenDo fun osc =>
      (powRun (-1) i).thenDo fun sign =>
        (endpointRun (2^p) i).thenDo fun endpoint =>
          (opDiv endpoint (2^p:ℕ)).thenDo fun mass =>
            (opSub 1 osc).thenDo fun t =>
              (opDiv sign D).thenDo fun d =>
                (opSub t d).thenDo fun r => opMul mass r

theorem ruleWeightRun_exact {p m i : ℕ} (h : order m = 2^p) (D : ℝ) :
    (ruleWeightRun p m i D).value = weight m D i := by
  simp only [ruleWeightRun, Exec.thenDo, halfAngleRun_exact, oscRun_exact,
    powRun_exact, endpointRun_exact, opDiv, opSub, opMul, weight, h]

theorem ruleWeightRun_cost_le (p m i : ℕ) (D : ℝ) :
    (ruleWeightRun p m i D).tape.length ≤ 3*p + m*(6*m*i+7)+i+7 := by
  simp only [ruleWeightRun, Exec.thenDo, halfAngleRun_cost, powRun_cost, endpointRun_cost,
    opDiv, opSub, opMul, List.length_cons, List.length_nil, List.length_append]
  have h := oscRun_cost_le i m (halfAngleRun p).value
  omega

def fejerRun (p m i : ℕ) : Exec ℝ :=
  (opSub (2^p:ℕ) 1).thenDo fun D => ruleWeightRun p m i D

def clenshawCurtisRun (p m i : ℕ) : Exec ℝ :=
  (opMul (2^p:ℕ) (2^p:ℕ)).thenDo fun u =>
    (opSub u 1).thenDo fun D => ruleWeightRun p m i D

theorem fejerRun_exact {p m i : ℕ} (h : order m = 2^p) :
    (fejerRun p m i).value = fejer m i := by
  rw [fejer, h]
  exact ruleWeightRun_exact h _

theorem clenshawCurtisRun_exact {p m i : ℕ} (h : order m = 2^p) :
    (clenshawCurtisRun p m i).value = clenshawCurtis m i := by
  rw [clenshawCurtis, h, pow_two]
  exact ruleWeightRun_exact h _

theorem fejerRun_cost_le (p m i : ℕ) :
    (fejerRun p m i).tape.length ≤ 3*p + m*(6*m*i+7)+i+8 := by
  simp only [fejerRun, Exec.thenDo, opSub, List.length_append, List.length_cons, List.length_nil]
  have h := ruleWeightRun_cost_le p m i ((2^p:ℕ)-1)
  omega

theorem clenshawCurtisRun_cost_le (p m i : ℕ) :
    (clenshawCurtisRun p m i).tape.length ≤ 3*p + m*(6*m*i+7)+i+9 := by
  simp only [clenshawCurtisRun, Exec.thenDo, opMul, opSub, List.length_append, List.length_cons, List.length_nil]
  have h := ruleWeightRun_cost_le p m i ((2^p:ℕ)*(2^p:ℕ)-1)
  omega

end
end ColdStartV13.VisitRuleArithmetic
