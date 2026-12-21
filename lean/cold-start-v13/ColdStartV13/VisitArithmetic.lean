import ColdStartV13.VisitCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact arithmetic for grid nodes and local polynomial primitives

No transcendental or integration oracle is needed for these operations.
The cosine recurrence shares its previous two values. The integration
formula is a finite polynomial-coefficient readout.
-/

namespace ColdStartV13.VisitArithmetic

open Real Polynomial Polynomial.Chebyshev
open MeasureTheory Set Finset
open Quadrature QuadratureTail VisitCoefficients VisitGrid VisitCost

noncomputable section

/-- Computed by p steps, each just one addition, division and square root. -/
def halfAngle : ℕ → ℝ
  | 0 => -1
  | p+1 => √((1+halfAngle p)/2)

theorem halfAngle_exact (p : ℕ) : halfAngle p = cos (π/(2^p:ℕ)) := by
  induction p with
  | zero => simp [halfAngle, cos_pi]
  | succ p ih =>
    rw [halfAngle, ih]
    push_cast
    rw [pow_succ, show π/((2:ℝ)^p*2) = π/(2^p:ℝ)/2 by ring]
    symm
    apply cos_half
    · exact (neg_nonpos.mpr pi_pos.le).trans (by positivity)
    · exact div_le_self pi_pos.le (one_le_pow₀ (by norm_num))

/-- Pair recursion shares the already computed two values (compute
the new multiplication/subtraction once). -/
def chebPair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,x)
  | j+1 => let y := chebPair x j; (y.2, 2*x*y.2-y.1)

theorem chebPair_exact (x : ℝ) (j : ℕ) :
    chebPair x j = ((T ℝ (j:ℤ)).eval x, (T ℝ ((j:ℤ)+1)).eval x) := by
  induction j with
  | zero => simp [chebPair]
  | succ j ih =>
    simp only [chebPair, ih, Nat.cast_succ]
    rw [add_assoc, show (1:ℤ)+1=2 by norm_num, T_add_two]
    simp

theorem dyadic_node_exact (p i : ℕ) :
    (1-(chebPair (halfAngle p) i).1)/2 = node (2^p) i := by
  rw [node, chebPair_exact, halfAngle_exact]
  change (1-(T ℝ (i:ℤ)).eval (cos (π/(2^p:ℕ))))/2 =
    (1-cos (angle (2^p) i))/2
  rw [T_real_cos, angle]
  push_cast
  congr 3
  ring

/-- The trace and scalar result are emitted by the same calls. A
`run` continuation consumes the existing value without recharging its
computation. -/
structure Exec (α : Type*) where
  value : α
  tape : List ScalarOp

def Exec.pure {α : Type*} (a : α) : Exec α := ⟨a, []⟩

def Exec.thenDo {α β : Type*} (x : Exec α) (f : α → Exec β) : Exec β :=
  let y := f x.value
  ⟨y.value, x.tape ++ y.tape⟩

def opAdd (x y : ℝ) : Exec ℝ := ⟨x+y, [.add]⟩
def opSub (x y : ℝ) : Exec ℝ := ⟨x-y, [.sub]⟩
def opMul (x y : ℝ) : Exec ℝ := ⟨x*y, [.mul]⟩
def opDiv (x y : ℝ) : Exec ℝ := ⟨x/y, [.div]⟩
def opSqrt (x : ℝ) : Exec ℝ := ⟨√x, [.sqrt]⟩

def halfAngleRun : ℕ → Exec ℝ
  | 0 => Exec.pure (-1)
  | p+1 => (halfAngleRun p).thenDo (fun x =>
    (opAdd 1 x).thenDo (fun y => (opDiv y 2).thenDo opSqrt))

def chebPairRun (x : ℝ) : ℕ → Exec (ℝ × ℝ)
  | 0 => Exec.pure (1,x)
  | j+1 => (chebPairRun x j).thenDo (fun y =>
    (opMul 2 x).thenDo (fun a => (opMul a y.2).thenDo (fun b =>
     (opSub b y.1).thenDo (fun c => Exec.pure (y.2,c)))))

theorem halfAngleRun_exact (p : ℕ) : (halfAngleRun p).value = halfAngle p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [halfAngleRun, halfAngle, Exec.thenDo, opAdd, opDiv, opSqrt, ih]

theorem chebPairRun_exact (j : ℕ) (x : ℝ) : (chebPairRun x j).value = chebPair x j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [chebPairRun, chebPair, Exec.thenDo, opMul, opSub, Exec.pure, ih]

theorem halfAngleRun_cost (p : ℕ) : (halfAngleRun p).tape.length = 3*p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [halfAngleRun, Exec.thenDo, opAdd, opDiv, opSqrt, ih, Nat.mul_succ]

theorem chebPairRun_cost (j : ℕ) (x : ℝ) : (chebPairRun x j).tape.length = 3*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [chebPairRun, Exec.thenDo, opMul, opSub, Exec.pure, ih, Nat.mul_succ]

def nodeRun (p i : ℕ) : Exec ℝ :=
  (halfAngleRun p).thenDo fun x =>
    (chebPairRun x i).thenDo fun y =>
      (opSub 1 y.1).thenDo fun z => opDiv z 2

theorem nodeRun_exact (p i : ℕ) : (nodeRun p i).value = node (2^p) i := by
  simpa only [nodeRun, Exec.thenDo, opSub, opDiv, halfAngleRun_exact, chebPairRun_exact] using
    dyadic_node_exact p i

theorem nodeRun_cost (p i : ℕ) : (nodeRun p i).tape.length = 3*p+3*i+2 := by
  simp [nodeRun, Exec.thenDo, opSub, opDiv, halfAngleRun_cost, chebPairRun_cost, Nat.add_assoc]

def shiftedModePoly (j : ℕ) : ℝ[X] := (T ℝ (j:ℤ)).comp (1- C 2*X)

theorem shiftedMode_eval (j : ℕ) (x : ℝ) :
    (shiftedModePoly j).eval x = mode j x := by
  simp only [shiftedModePoly, mode, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X]

theorem shiftedMode_degree (j : ℕ) : (shiftedModePoly j).natDegree ≤ j := by
  apply (natDegree_comp_le).trans
  have h : (1 - C (2:ℝ)*X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  rw [natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left j h).trans_eq (mul_one j)

def weightPoly (p : ℕ) (R : ℝ) : ℝ[X] :=
  C ((2^p:ℕ) * alpha p R) * (1-C (alpha p R)*X)^(2^p-1)

theorem weightPoly_eval (p : ℕ) (R x : ℝ) :
    (weightPoly p R).eval x = gradeWeight p R x := by
  simp only [weightPoly, gradeWeight, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]

theorem weightPoly_degree (p : ℕ) (R : ℝ) : (weightPoly p R).natDegree ≤ 2^p-1 := by
  apply (natDegree_mul_le).trans
  rw [natDegree_C, zero_add]
  apply natDegree_pow_le.trans
  have h : (1-C (alpha p R)*X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simp))
  exact (Nat.mul_le_mul_left _ h).trans_eq (mul_one _)

/-- Dense-vector, fixed-length interface. The coefficient read is from
stored polynomial data, and all powers of v can be built via iteration. -/
def integPolynomial (P : ℝ[X]) (len : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ range len, P.coeff j * v^(j+1)/(j+1:ℕ)

theorem integPolynomial_exact (P : ℝ[X]) {len : ℕ} (h : P.natDegree < len) (v : ℝ) :
    integPolynomial P len v = ∫ x in (0:ℝ)..v, P.eval x := by
  have he (x : ℝ) : P.eval x = ∑ j ∈ range len, P.coeff j * x^j := by
    conv => lhs; rw [as_sum_range_C_mul_X_pow' P h]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := fun j x => P.coeff j * x^j) (fun j _ =>
    ((continuous_id.pow j).const_mul (P.coeff j)).intervalIntegrable _ _)]
  simp only [integPolynomial]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero,
    Nat.cast_add_one, mul_div_assoc]

theorem unweighted_moments_coeff (j : ℕ) (v : ℝ) :
    moments (fun _ => 1) v j = integPolynomial (shiftedModePoly j) (j+1) v := by
  rw [integPolynomial_exact _ (Nat.lt_succ_of_le (shiftedMode_degree j))]
  simp only [moments, one_mul, shiftedMode_eval]

theorem graded_moments_coeff (p j : ℕ) (R v : ℝ) :
    moments (gradeWeight p R) v j =
      integPolynomial (weightPoly p R * shiftedModePoly j) (2^p+j) v := by
  have h : (weightPoly p R * shiftedModePoly j).natDegree < 2^p+j := by
    have h0 : 0 < (2^p:ℕ) := by positivity
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add (weightPoly_degree p R)
      (shiftedMode_degree j))) (by omega)
  rw [integPolynomial_exact _ h]
  simp only [moments, eval_mul, weightPoly_eval, shiftedMode_eval]

/-- Process each dense coefficient from left to right, looping through
the running power of v. This includes its computation in the tape. -/
def integLoop (coeff : ℕ → ℝ) (v : ℝ) : ℕ → Exec (ℝ × ℝ)
  | 0 => Exec.pure (0,1)
  | j+1 => (integLoop coeff v j).thenDo fun acc =>
      (opMul acc.2 v).thenDo fun y =>
        (opMul (coeff j) y).thenDo fun term =>
          (opDiv term (j+1:ℕ)).thenDo fun a =>
            (opAdd acc.1 a).thenDo fun s => Exec.pure (s,y)

theorem integLoop_exact (coeff : ℕ → ℝ) (v : ℝ) (n : ℕ) :
    (integLoop coeff v n).value =
      ((∑ j ∈ range n, coeff j * v^(j+1)/(j+1:ℕ)), v^n) := by
  induction n with
  | zero => simp [integLoop, Exec.pure]
  | succ n ih =>
    simp only [integLoop, Exec.thenDo, opMul, opDiv, opAdd, Exec.pure, ih,
      Finset.sum_range_succ, pow_succ]

theorem integLoop_cost (coeff : ℕ → ℝ) (v : ℝ) (n : ℕ) :
    (integLoop coeff v n).tape.length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [integLoop, Exec.thenDo, opMul, opDiv, opAdd, Exec.pure, ih, Nat.mul_succ]

theorem integLoop_correct (P : ℝ[X]) (v : ℝ) {n : ℕ} (h : P.natDegree < n) :
    (integLoop P.coeff v n).value.1 = ∫ x in (0:ℝ)..v, P.eval x := by
  rw [integLoop_exact]
  exact integPolynomial_exact P h v

end
end ColdStartV13.VisitArithmetic
