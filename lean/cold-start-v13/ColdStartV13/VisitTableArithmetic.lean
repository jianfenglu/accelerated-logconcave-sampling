import ColdStartV13.VisitReadArithmetic
import ColdStartV13.VisitController

/-!
# Charged computation of the actual local cube coefficient matrix

Each of the eight tensor terms uses three verified DCT-I cardinal
readouts. Geometry and entry formation are counted in the same tape.
The matrix budget is polynomial in the actual grid order, with no
integration/solve/force oracle needed to form these local rows.
-/

namespace ColdStartV13.VisitTableArithmetic

open Finset VisitArithmetic VisitDenseArithmetic VisitReadArithmetic VisitRuleArithmetic
open VisitGrid VisitShift VisitCoefficients VisitController

noncomputable section

def bin (op : ℝ → ℝ → Exec ℝ) (u v : Exec ℝ) : Exec ℝ :=
  u.thenDo fun a => v.thenDo fun b => op a b

def add := bin opAdd
def sub := bin opSub
def mul := bin opMul
def divide := bin opDiv
def pure := Exec.pure (α:=ℝ)

theorem add_val (x y : Exec ℝ) : (add x y).value = x.value+y.value := rfl
theorem sub_val (x y : Exec ℝ) : (sub x y).value = x.value-y.value := rfl
theorem mul_val (x y : Exec ℝ) : (mul x y).value = x.value*y.value := rfl
theorem divide_val (x y : Exec ℝ) : (divide x y).value = x.value/y.value := rfl

theorem add_cost (x y : Exec ℝ) : (add x y).tape.length = x.tape.length+y.tape.length+1 := by
  simp [add, bin, Exec.thenDo, opAdd, Nat.add_assoc]
theorem sub_cost (x y : Exec ℝ) : (sub x y).tape.length = x.tape.length+y.tape.length+1 := by
  simp [sub, bin, Exec.thenDo, opSub, Nat.add_assoc]
theorem mul_cost (x y : Exec ℝ) : (mul x y).tape.length = x.tape.length+y.tape.length+1 := by
  simp [mul, bin, Exec.thenDo, opMul, Nat.add_assoc]
theorem divide_cost (x y : Exec ℝ) : (divide x y).tape.length = x.tape.length+y.tape.length+1 := by
  simp [divide, bin, Exec.thenDo, opDiv, Nat.add_assoc]

private theorem dyadicSq (p : ℕ) : 2^(2*p) = ((2^p)^2:ℕ) := by
  rw [Nat.mul_comm 2 p, pow_mul]

def dRun (p : ℕ) (R u v z : ℝ) (k : Cube p) : Exec ℝ :=
  mul (mul (valueReadRun (2*p) u k.1) (gradeReadRun p R v k.2.1))
    (valueReadRun p z k.2.2)

def zdRun (p : ℕ) (R u : ℝ) (k : Cube p) : Exec ℝ :=
  mul (mul (integralReadRun (2*p) u k.1) (gradeReadRun p R 1 k.2.1))
    (slopeReadRun p k.2.2)

def gOneRun (p : ℕ) (u v : ℝ) (k : Cube p) : Exec ℝ :=
  mul (mul (integralReadRun (2*p) u k.1) (valueReadRun p v k.2.1))
    (valueReadRun p (1/2) k.2.2)

def zOneRun (p : ℕ) (u z : ℝ) (k : Cube p) : Exec ℝ :=
  mul (mul (valueReadRun (2*p) u k.1) (valueReadRun p 0 k.2.1))
    (integralReadRun p z k.2.2)

private theorem dct_val_exact (p : ℕ) (v : ℝ) (i : ℕ) :
    (valueReadRun p v i).value = datumWeight (2^p) (fun j => QuadratureTail.mode j v) i := by
  simp only [valueReadRun, dctEntryRun_exact, modeRun_exact]
private theorem dct_integ_exact (p : ℕ) (v : ℝ) (i : ℕ) :
    (integralReadRun p v i).value = datumWeight (2^p) (moments (fun _ => 1) v) i := by
  simp only [integralReadRun, dctEntryRun_exact, modalPrimitive_exact (Nat.lt_succ_self _)]
private theorem dct_grade_exact (p : ℕ) (R v : ℝ) (i : ℕ) :
    (gradeReadRun p R v i).value = datumWeight (2^p) (moments (gradeWeight p R) v) i := by
  simp only [gradeReadRun, dctEntryRun_exact, gradedPrimitive_exact]
private theorem dct_slope_exact (p i : ℕ) :
    (slopeReadRun p i).value = datumWeight (2^p) (fun j => QuadratureTail.modeSlope j (1/2)) i := by
  simp only [slopeReadRun, dctEntryRun_exact, slopeRun_exact]

theorem dRun_exact (p : ℕ) (R u v z : ℝ) (k : Cube p) :
    (dRun p R u v z k).value = dRow p R u v z k := by
  simp only [dRun, mul_val, dct_val_exact, dct_grade_exact, dRow, tensor, value, integ, readRow, dyadicSq]

theorem zdRun_exact (p : ℕ) (R u : ℝ) (k : Cube p) :
    (zdRun p R u k).value = zdRow p R u k := by
  simp only [zdRun, mul_val, dct_integ_exact, dct_grade_exact, dct_slope_exact, zdRow,
    tensor, slopeMid, integ, readRow, dyadicSq]
  rfl

def thetaWRun (p : ℕ) (r δ R ψ u v z : ℝ) (k : Cube p) : Exec ℝ :=
  sub (mul (pure r) (sub (sub (dRun p R u 1 (1/2) k) (dRun p R 0 1 (1/2) k)) (dRun p R u v z k)))
    (mul (divide (pure δ) (pure ψ)) (zdRun p R u k))

def thetaGRun (p : ℕ) (r δ ψ u z : ℝ) (k : Cube p) : Exec ℝ :=
  add (mul (pure δ) (sub (gOneRun p u 0 k) (gOneRun p u 1 k)))
    (mul (mul (pure r) (pure ψ)) (sub (zOneRun p u z k) (zOneRun p u (1/2) k)))

theorem thetaWRun_exact (p : ℕ) (r δ R L u v z : ℝ) (k : Cube p) :
    (thetaWRun p r δ R (R^2/L) u v z k).value = thetaW p r δ R L u v z k := by
  simp only [thetaWRun, pure, Exec.pure, sub_val, mul_val, divide_val, dRun_exact, zdRun_exact, thetaW,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem thetaGRun_exact (p : ℕ) (r δ R L u z : ℝ) (k : Cube p) :
    (thetaGRun p r δ (R^2/L) u z k).value = thetaG p r δ R L u z k := by
  simp only [thetaGRun, pure, Exec.pure, add_val, sub_val, mul_val, thetaG,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gRow, zRow, gOneRun, zOneRun,
    tensor, dct_val_exact, dct_integ_exact, value, readRow, dyadicSq]
  rfl

def geometricCore (p : ℕ) (r δ R L : ℝ) (j k : Cube p) : Exec ℝ :=
  (nodeRun (2*p) j.1).thenDo fun u =>
    (nodeRun p j.2.1).thenDo fun v =>
      (nodeRun p j.2.2).thenDo fun z =>
        (alphaRun p R).thenDo fun α =>
          (sub (pure 1) (mul (pure α) (pure v))).thenDo fun a =>
            (powRun a (2^p)).thenDo fun b =>
              (opSub 1 b).thenDo fun t =>
                (divide (mul (pure R) (pure R)) (pure L)).thenDo fun ψ =>
                  (mul (pure ψ) (sub (pure (1/2)) (pure z))).thenDo fun θ =>
                    add (mul (mul (pure r) (pure t)) (thetaWRun p r δ R ψ u v z k))
                      (mul (mul (pure r) (pure θ)) (thetaGRun p r δ ψ u z k))

theorem geometricCore_exact (p : ℕ) (r δ R L : ℝ) (j k : Cube p) :
    (geometricCore p r δ R L j k).value = coefficient p r δ R L j k := by
  simp only [geometricCore, coefficient, Exec.thenDo, nodeRun_exact, alphaRun_exact, powRun_exact, opSub,
    pure, Exec.pure, sub_val, mul_val, divide_val, add_val, dyadicSq, ← pow_two R, thetaWRun_exact,
    thetaGRun_exact, tAt, time, θAt, tilt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

def readBudget (p : ℕ) : ℕ := 64*(((2^p)^2:ℕ)+1)^3

private theorem smallBudget_le (p : ℕ) : 64*(2^p+1)^3 ≤ readBudget p := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.le_self_pow (by decide) _) 1

private theorem axis_num (p : ℕ) (i : Clock p) : i.val ≤ 2^(2*p) := by
  rw [dyadicSq]
  exact Nat.le_of_lt_succ i.isLt

private theorem read_d_cost (p : ℕ) (R u v z : ℝ) (k : Cube p) :
    (dRun p R u v z k).tape.length ≤ 3*readBudget p+2 := by
  have h1 := valueReadRun_cost_le (2*p) u (axis_num p k.1)
  rw [dyadicSq] at h1
  have h2 := (gradeReadRun_cost_le p R v (Nat.le_of_lt_succ k.2.1.isLt)).trans (smallBudget_le p)
  have h3 := (valueReadRun_cost_le p z (Nat.le_of_lt_succ k.2.2.isLt)).trans (smallBudget_le p)
  simp only [dRun, mul_cost]
  change (valueReadRun (2*p) u k.1).tape.length ≤ readBudget p at h1
  omega

private theorem read_zd_cost (p : ℕ) (R u : ℝ) (k : Cube p) :
    (zdRun p R u k).tape.length ≤ 3*readBudget p+2 := by
  have h1 := integralReadRun_cost_le (2*p) u (axis_num p k.1)
  rw [dyadicSq] at h1
  have h2 := (gradeReadRun_cost_le p R 1 (Nat.le_of_lt_succ k.2.1.isLt)).trans (smallBudget_le p)
  have h3 := (slopeReadRun_cost_le p (Nat.le_of_lt_succ k.2.2.isLt)).trans (smallBudget_le p)
  simp only [zdRun, mul_cost]
  change (integralReadRun (2*p) u k.1).tape.length ≤ readBudget p at h1
  omega

private theorem read_g_cost (p : ℕ) (u v : ℝ) (k : Cube p) :
    (gOneRun p u v k).tape.length ≤ 3*readBudget p+2 := by
  have h1 := integralReadRun_cost_le (2*p) u (axis_num p k.1)
  rw [dyadicSq] at h1
  have h2 := (valueReadRun_cost_le p v (Nat.le_of_lt_succ k.2.1.isLt)).trans (smallBudget_le p)
  have h3 := (valueReadRun_cost_le p (1/2) (Nat.le_of_lt_succ k.2.2.isLt)).trans (smallBudget_le p)
  simp only [gOneRun, mul_cost]
  change (integralReadRun (2*p) u k.1).tape.length ≤ readBudget p at h1
  omega

private theorem read_z_cost (p : ℕ) (u z : ℝ) (k : Cube p) :
    (zOneRun p u z k).tape.length ≤ 3*readBudget p+2 := by
  have h1 := valueReadRun_cost_le (2*p) u (axis_num p k.1)
  rw [dyadicSq] at h1
  have h2 := (valueReadRun_cost_le p 0 (Nat.le_of_lt_succ k.2.1.isLt)).trans (smallBudget_le p)
  have h3 := (integralReadRun_cost_le p z (Nat.le_of_lt_succ k.2.2.isLt)).trans (smallBudget_le p)
  simp only [zOneRun, mul_cost]
  change (valueReadRun (2*p) u k.1).tape.length ≤ readBudget p at h1
  omega

theorem thetaWRun_cost_le (p : ℕ) (r δ R ψ u v z : ℝ) (k : Cube p) :
    (thetaWRun p r δ R ψ u v z k).tape.length ≤ 12*readBudget p+14 := by
  simp only [thetaWRun, pure, Exec.pure, mul_cost, sub_cost, divide_cost, List.length_nil]
  have h1 := read_d_cost p R u 1 (1/2) k
  have h2 := read_d_cost p R 0 1 (1/2) k
  have h3 := read_d_cost p R u v z k
  have h4 := read_zd_cost p R u k
  omega

theorem thetaGRun_cost_le (p : ℕ) (r δ ψ u z : ℝ) (k : Cube p) :
    (thetaGRun p r δ ψ u z k).tape.length ≤ 12*readBudget p+14 := by
  simp only [thetaGRun, pure, Exec.pure, mul_cost, sub_cost, add_cost, List.length_nil]
  have h1 := read_g_cost p u 0 k
  have h2 := read_g_cost p u 1 k
  have h3 := read_z_cost p u z k
  have h4 := read_z_cost p u (1/2) k
  omega

theorem geometricCore_cost_le (p : ℕ) (r δ R L : ℝ) (j k : Cube p) :
    (geometricCore p r δ R L j k).tape.length ≤
      24*readBudget p + 13*p + 3*j.1.val + 3*j.2.1.val + 3*j.2.2.val + 2^p+51 := by
  simp only [geometricCore, Exec.thenDo, List.length_append, nodeRun_cost, alphaRun_cost,
    pure, Exec.pure, sub_cost, mul_cost, add_cost, divide_cost, powRun_cost, opSub,
    List.length_cons, List.length_nil]
  have hW := thetaWRun_cost_le p r δ R
    ((divide (mul (pure R) (pure R)) (pure L)).value)
    (nodeRun (2*p) j.1).value (nodeRun p j.2.1).value (nodeRun p j.2.2).value k
  have hG := thetaGRun_cost_le p r δ
    ((divide (mul (pure R) (pure R)) (pure L)).value)
    (nodeRun (2*p) j.1).value (nodeRun p j.2.2).value k
  dsimp only [pure, Exec.pure] at hW hG
  omega

private theorem p_le_pow_two (p : ℕ) : p ≤ 2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    have hh : 0 < (2^p:ℕ) := by positivity
    omega

theorem geometricCore_uniform (p : ℕ) (r δ R L : ℝ) (j k : Cube p) :
    (geometricCore p r δ R L j k).tape.length ≤ 2048*(((2^p)^2:ℕ)+1)^3 := by
  let m := ((2^p)^2:ℕ)+1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm3 : m ≤ m^3 := Nat.le_self_pow (by decide) _
  have hM : (2^p:ℕ) ≤ m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by dsimp [m]; omega)
  have hp : p ≤ m := (p_le_pow_two p).trans hM
  have h1 : j.1.val ≤ m := by dsimp [m]; have hh := j.1.isLt; omega
  have h2 : j.2.1.val ≤ m := (Nat.le_of_lt_succ j.2.1.isLt).trans hM
  have h3 : j.2.2.val ≤ m := (Nat.le_of_lt_succ j.2.2.isLt).trans hM
  have hb := geometricCore_cost_le p r δ R L j k
  change (geometricCore p r δ R L j k).tape.length ≤ 24*(64*m^3) + 13*p +
    3*j.1.val+3*j.2.1.val+3*j.2.2.val+2^p+51 at hb
  change _ ≤ 2048*m^3
  exact hb.trans (by omega)

/-- Finite ordered table generation. Append each computed tape after the
previous one; never reevaluate cells when later reading the result. -/
def mapRun {I E : Type*} (run : I → Exec E) : List I → Exec (List E)
  | [] => Exec.pure []
  | i::rest => (run i).thenDo fun x =>
      (mapRun run rest).thenDo fun xs => Exec.pure (x::xs)

theorem mapRun_exact {I E : Type*} (run : I → Exec E) (is : List I) :
    (mapRun run is).value = is.map fun i => (run i).value := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [mapRun, Exec.thenDo, Exec.pure, ih]

theorem mapRun_cost_le {I E : Type*} (run : I → Exec E) (is : List I)
    (b : ℕ) (h : ∀ i ∈ is, (run i).tape.length ≤ b) :
    (mapRun run is).tape.length ≤ is.length*b := by
  induction is with
  | nil => simp [mapRun, Exec.pure]
  | cons i is ih =>
    simp only [mapRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append, List.length_cons]
    have hi := h i List.mem_cons_self
    have hs := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [Nat.add_mul, one_mul]
    omega

def localTableRun (p : ℕ) (r δ R L : ℝ) : Exec (List (List ℝ)) :=
  mapRun (fun j => mapRun (geometricCore p r δ R L j) (allCube p)) (allCube p)

theorem localTableRun_exact (p : ℕ) (r δ R L : ℝ) :
    (localTableRun p r δ R L).value =
      (allCube p).map (fun j => (allCube p).map fun k => coefficient p r δ R L j k) := by
  simp only [localTableRun, mapRun_exact, geometricCore_exact]

theorem localTableRun_cost_le (p : ℕ) (r δ R L : ℝ) :
    (localTableRun p r δ R L).tape.length ≤ 2048*(((2^p)^2:ℕ)+1)^3 * blockSize p ^ 2 := by
  unfold localTableRun
  let b := 2048*(((2^p)^2:ℕ)+1)^3
  have he : (allCube p).length = blockSize p := allCube_length p
  have ht := mapRun_cost_le _ (allCube p) (blockSize p*b) (fun j _ =>
      (mapRun_cost_le (geometricCore p r δ R L j) (allCube p) b
        (fun k _ => geometricCore_uniform p r δ R L j k)).trans_eq (by rw [he]))
  exact ht.trans_eq (by rw [he]; unfold b; ring)

/-- With M=2^p≥16, the complete scalar local matrix fits in n^5
operations for n=M^4. This is only matrix formation, not the entire
per-visit arithmetic (center vectors, shifts, and recursive returns). -/
theorem localTableRun_n5 (p : ℕ) (r δ R L : ℝ) (hp : 4 ≤ p) :
    (localTableRun p r δ R L).tape.length ≤ ((2^p)^4:ℕ)^5 := by
  let M := (2^p:ℕ)
  have hm : 16 ≤ M := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    norm_num at hh
    exact hh
  have hm1 : M+1 ≤ 2*M := by omega
  have hm2 : M^2+1 ≤ 2*M^2 := by
    have hh : 0 < M^2 := Nat.pow_pos (by omega)
    omega
  have hb : blockSize p ≤ 8*M^4 := by
    unfold blockSize
    change (M^2+1)*(M+1)*(M+1) ≤ _
    exact (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm1) hm1).trans_eq (by ring)
  have hcoef : 1048576 ≤ M^6 :=
    (show 1048576 ≤ 16^6 by decide).trans (Nat.pow_le_pow_left hm 6)
  calc
    _ ≤ 2048*(M^2+1)^3*blockSize p^2 := localTableRun_cost_le p r δ R L
    _ ≤ 2048*(2*M^2)^3*(8*M^4)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left hm2 3))
        (Nat.pow_le_pow_left hb 2)
    _ = 1048576*M^14 := by ring
    _ ≤ M^6*M^14 := Nat.mul_le_mul_right _ hcoef
    _ = _ := by change M^6*M^14 = (M^4)^5; ring

end
end ColdStartV13.VisitTableArithmetic
