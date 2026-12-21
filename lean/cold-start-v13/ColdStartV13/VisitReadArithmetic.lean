import ColdStartV13.VisitRuleArithmetic

/-!
# Counted arithmetic for a scalar cardinal-row coefficient

This connects the primitive generators back to a single coefficient
of the actual DCT-I interpolation operator used in §4.
-/

namespace ColdStartV13.VisitReadArithmetic

open Polynomial Polynomial.Chebyshev Real Finset
open Quadrature QuadratureTail VisitArithmetic VisitDenseArithmetic VisitRuleArithmetic VisitCoefficients

noncomputable section

def modeRun (j : ℕ) (x : ℝ) : Exec ℝ :=
  (opMul 2 x).thenDo fun y =>
    (opSub 1 y).thenDo fun z =>
      (chebPairRun z j).thenDo fun c => Exec.pure c.1

theorem modeRun_exact (j : ℕ) (x : ℝ) : (modeRun j x).value = mode j x := by
  simp only [modeRun, Exec.thenDo, opMul, opSub, chebPairRun_exact, chebPair_exact, Exec.pure, mode]

theorem modeRun_cost (j : ℕ) (x : ℝ) : (modeRun j x).tape.length = 3*j+2 := by
  simp [modeRun, Exec.thenDo, Exec.pure, opMul, opSub, chebPairRun_cost]

private theorem shiftedMode_slope_eq (j : ℕ) (x : ℝ) :
    (shiftedModePoly j).derivative.eval x = modeSlope j x := by
  apply HasDerivAt.unique _ (mode_hasDerivAt j x)
  simpa only [shiftedMode_eval] using (shiftedModePoly j).hasDerivAt x

def slopeTerm (x : ℝ) (u : Array ℝ) (i : ℕ) : Exec ℝ :=
  (opMul (i+1:ℕ) (readCell u (i+1))).thenDo fun c =>
    (powRun x i).thenDo fun z => opMul c z

theorem slopeTerm_correct {u : Array ℝ} {P : ℝ[X]} {n i : ℕ} (hu : Represents u P n)
    (hi : i+1 < n) (x : ℝ) :
    (slopeTerm x u i).value = P.derivative.coeff i * x^i := by
  simp only [slopeTerm, Exec.thenDo, opMul, hu.2 _ hi, powRun_exact, coeff_derivative]
  push_cast
  ring

theorem slopeTerm_cost (x : ℝ) (u : Array ℝ) (i : ℕ) :
    (slopeTerm x u i).tape.length = i+2 := by
  simp [slopeTerm, Exec.thenDo, opMul, powRun_cost]

def slopeRun (j : ℕ) (x : ℝ) : Exec ℝ :=
  (modeBlocks (j+2) j).thenDo fun u =>
    sumRun (slopeTerm x u.1) (j+1)

theorem slopeRun_exact (j : ℕ) (x : ℝ) : (slopeRun j x).value = modeSlope j x := by
  let P := shiftedModePoly j
  have hd : P.derivative.natDegree < j+1 :=
    (natDegree_derivative_le _).trans_lt (by have hh := shiftedMode_degree j; dsimp [P]; omega)
  have he : P.derivative.eval x = ∑ i ∈ range (j+1), P.derivative.coeff i * x^i := by
    conv => lhs; rw [as_sum_range_C_mul_X_pow' _ hd]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_X, eval_pow]
  rw [← shiftedMode_slope_eq]
  change (sumRun (slopeTerm x (modeBlocks (j+2) j).value.1) (j+1)).value = P.derivative.eval x
  rw [sumRun_exact, he]
  apply sum_congr rfl fun i hi => ?_
  have hh := mem_range.mp hi
  exact slopeTerm_correct (modeBlocks_correct _ _).1 (by omega) x

theorem slopeRun_cost_le (j : ℕ) (x : ℝ) : (slopeRun j x).tape.length ≤
    4*(j+2)*j + (j+1)*(j+3) := by
  simp only [slopeRun, Exec.thenDo, List.length_append, modeBlocks_cost]
  exact Nat.add_le_add_left (sumRun_cost_le _ _ (j+2) (fun i hi => by rw [slopeTerm_cost]; omega)) _

def dctTerm (order i j : ℕ) (base mass : ℝ) (read : ℕ → Exec ℝ) : Exec ℝ :=
  (read j).thenDo fun c =>
    (chebPairRun base (j*i)).thenDo fun y =>
      (endpointRun order j).thenDo fun t =>
        (opMul 2 t).thenDo fun s =>
          (opDiv s order).thenDo fun w =>
            (opMul mass y.1).thenDo fun b =>
              (opMul w b).thenDo fun a => opMul c a

def dctEntryRun (p i : ℕ) (read : ℕ → Exec ℝ) : Exec ℝ :=
  (halfAngleRun p).thenDo fun base =>
    (endpointRun (2^p) i).thenDo fun mass =>
      sumRun (fun j => dctTerm (2^p) i j base mass read) (2^p+1)

theorem dctEntryRun_exact (p i : ℕ) (read : ℕ → Exec ℝ) :
    (dctEntryRun p i read).value = datumWeight (2^p) (fun j => (read j).value) i := by
  simp only [dctEntryRun, Exec.thenDo, endpointRun_exact, sumRun_exact, datumWeight]
  apply sum_congr rfl fun j _ => ?_
  simp only [dctTerm, Exec.thenDo, opMul, opDiv, chebPairRun_exact, chebPair_exact,
    halfAngleRun_exact, halfAngle_exact, T_real_cos, endpointRun_exact]
  congr 3
  unfold angle
  push_cast
  ring

theorem dctTerm_cost (order i j : ℕ) (base mass : ℝ) (read : ℕ → Exec ℝ) :
    (dctTerm order i j base mass read).tape.length = (read j).tape.length + 3*j*i + 7 := by
  simp only [dctTerm, Exec.thenDo, opMul, opDiv, List.length_cons, List.length_nil, List.length_append,
    chebPairRun_cost, endpointRun_cost]
  ring

theorem dctEntryRun_cost_le (p i bound : ℕ) (read : ℕ → Exec ℝ)
    (h : ∀ j ≤ 2^p, (read j).tape.length ≤ bound) :
    (dctEntryRun p i read).tape.length ≤ 3*p+2 + (2^p+1)*(bound+3*(2^p)*i+8) := by
  simp only [dctEntryRun, Exec.thenDo, List.length_append, halfAngleRun_cost, endpointRun_cost]
  have ht := sumRun_cost_le
    (fun j => dctTerm (2^p) i j (halfAngleRun p).value (endpointRun (2^p) i).value read)
    (2^p+1) (bound+3*(2^p)*i+7) (fun j hj => by
      rw [dctTerm_cost]
      have hu := h j (by omega)
      have hv := Nat.mul_le_mul_right i (Nat.mul_le_mul_left 3 (show j ≤ 2^p by omega))
      omega)
  have he : bound+3*(2^p)*i+8 = bound+3*(2^p)*i+7+1 := by omega
  rw [he]
  simpa only [Nat.add_assoc] using Nat.add_le_add_left ht (3*p+2)

def valueReadRun (p : ℕ) (v : ℝ) (i : ℕ) : Exec ℝ :=
  dctEntryRun p i (fun j => modeRun j v)

def slopeReadRun (p : ℕ) (i : ℕ) : Exec ℝ :=
  dctEntryRun p i (fun j => slopeRun j (1/2))

def integralReadRun (p : ℕ) (v : ℝ) (i : ℕ) : Exec ℝ :=
  dctEntryRun p i (fun j => modalPrimitive (j+1) j v)

def gradeReadRun (p : ℕ) (R v : ℝ) (i : ℕ) : Exec ℝ :=
  dctEntryRun p i (fun j => gradedPrimitive p j R v)

theorem valueReadRun_exact (p : ℕ) (v : ℝ) (i : Index (2^p)) :
    (valueReadRun p v i).value = value (2^p) v i := by
  simp only [valueReadRun, dctEntryRun_exact, modeRun_exact, value, readRow]

theorem slopeReadRun_exact (p : ℕ) (i : Index (2^p)) :
    (slopeReadRun p i).value = slopeMid (2^p) i := by
  simp only [slopeReadRun, dctEntryRun_exact, slopeRun_exact, slopeMid, readRow]

theorem integralReadRun_exact (p : ℕ) (v : ℝ) (i : Index (2^p)) :
    (integralReadRun p v i).value = integ (2^p) (fun _ => 1) v i := by
  simp only [integralReadRun, dctEntryRun_exact, modalPrimitive_exact (Nat.lt_succ_self _), integ, readRow]

theorem gradeReadRun_exact (p : ℕ) (R v : ℝ) (i : Index (2^p)) :
    (gradeReadRun p R v i).value = integ (2^p) (gradeWeight p R) v i := by
  simp only [gradeReadRun, dctEntryRun_exact, gradedPrimitive_exact, integ, readRow]

private theorem pow_two_self_le (p : ℕ) : p ≤ 2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    have hp : 0 < (2^p:ℕ) := by positivity
    omega

private theorem gradeRead_bound_sub (p j : ℕ) (R v : ℝ) (hj : j ≤ 2^p) :
    (gradedPrimitive p j R v).tape.length ≤ 42*(2^p+1)^2 := by
  let m := 2^p+1
  let n := 2^p+j
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hp : p ≤ m := (pow_two_self_le p).trans (by dsimp [m]; omega)
  have hj' : j ≤ m := by dsimp [m]; omega
  have hn : n ≤ 2*m := by dsimp [n,m]; omega
  have hmo : 2^p-1 ≤ m := by dsimp [m]; omega
  have h1 : p+7 ≤ 8*m^2 := by nlinarith only [hp, hm]
  have h2 : 4*n*(2^p-1) ≤ 8*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hmo).trans_eq (by ring)
  have h3 : 4*n*j ≤ 8*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hj').trans_eq (by ring)
  have h4 : 2*n^2 ≤ 8*m^2 :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2)).trans_eq (by ring)
  have h5 : 5*n ≤ 10*m^2 := by nlinarith only [hm, hn]
  have hb := gradedPrimitive_cost_le p j R v
  change (gradedPrimitive p j R v).tape.length ≤ p+7+4*n*(2^p-1)+4*n*j+2*n^2+5*n at hb
  change (gradedPrimitive p j R v).tape.length ≤ 42*m^2
  exact hb.trans (by omega)

private theorem slopeRead_bound_sub (p j : ℕ) (hj : j ≤ 2^p) :
    (slopeRun j (1/2)).tape.length ≤ 42*(2^p+1)^2 := by
  let m := 2^p+1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hj1 : j+1 ≤ m := by dsimp [m]; omega
  have hj2 : j+2 ≤ 2*m := by omega
  have hj3 : j+3 ≤ 3*m := by omega
  have h1 : 4*(j+2)*j ≤ 8*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hj2) (by omega : j ≤ m)).trans_eq (by ring)
  have h2 : (j+1)*(j+3) ≤ 3*m^2 :=
    (Nat.mul_le_mul hj1 hj3).trans_eq (by ring)
  change (slopeRun j (1/2)).tape.length ≤ 42*m^2
  exact (slopeRun_cost_le j (1/2)).trans (by omega)

private theorem datum_bound (p i : ℕ) (hi : i ≤ 2^p) (read : ℕ → Exec ℝ)
    (h : ∀ j ≤ 2^p, (read j).tape.length ≤ 42*(2^p+1)^2) :
    (dctEntryRun p i read).tape.length ≤ 64*(2^p+1)^3 := by
  let m := 2^p+1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hp : p ≤ m := (pow_two_self_le p).trans (by dsimp [m]; omega)
  have hmi : 2^p ≤ m ∧ i ≤ m := by dsimp [m]; omega
  have h1 : 3*(2^p)*i ≤ 3*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hmi.1) hmi.2).trans_eq (by ring)
  have h2 : 42*m^2+3*(2^p)*i+8 ≤ 53*m^2 := by nlinarith only [h1,hm]
  have h3 : m*(42*m^2+3*(2^p)*i+8) ≤ 53*m^3 :=
    (Nat.mul_le_mul_left m h2).trans_eq (by ring)
  have hm3 : m ≤ m^3 := Nat.le_self_pow (by decide) _
  have h4 : 3*p+2 ≤ 11*m^3 := by omega
  have hb := dctEntryRun_cost_le p i _ read h
  change (dctEntryRun p i read).tape.length ≤ 3*p+2+m*(42*m^2+3*(2^p)*i+8) at hb
  change (dctEntryRun p i read).tape.length ≤ 64*m^3
  exact hb.trans (by omega)

theorem valueReadRun_cost_le (p : ℕ) (v : ℝ) {i : ℕ} (hi : i ≤ 2^p) :
    (valueReadRun p v i).tape.length ≤ 64*(2^p+1)^3 := by
  apply datum_bound _ _ hi
  intro j hj
  rw [modeRun_cost]
  nlinarith

theorem slopeReadRun_cost_le (p : ℕ) {i : ℕ} (hi : i ≤ 2^p) :
    (slopeReadRun p i).tape.length ≤ 64*(2^p+1)^3 :=
  datum_bound p i hi _ (fun j hj => slopeRead_bound_sub p j hj)

theorem integralReadRun_cost_le (p : ℕ) (v : ℝ) {i : ℕ} (hi : i ≤ 2^p) :
    (integralReadRun p v i).tape.length ≤ 64*(2^p+1)^3 := by
  apply datum_bound _ _ hi
  intro j hj
  rw [modalPrimitive_cost]
  nlinarith

theorem gradeReadRun_cost_le (p : ℕ) (R v : ℝ) {i : ℕ} (hi : i ≤ 2^p) :
    (gradeReadRun p R v i).tape.length ≤ 64*(2^p+1)^3 :=
  datum_bound p i hi _ (fun j hj => gradeRead_bound_sub p j R v hj)

end
end ColdStartV13.VisitReadArithmetic
