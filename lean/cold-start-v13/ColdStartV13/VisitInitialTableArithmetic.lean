import ColdStartV13.VisitHilbertSolve
import ColdStartV13.VisitTableArithmetic

/-!
# Counted initial Fejér coefficient table in controller order

Every coefficient of A_* is now built from actual quadrature, exact
polynomial Cauchy solve and integrated fitted primitives. This table
includes the padded zero columns used in the stored-row controller.
-/

namespace ColdStartV13.VisitInitialTableArithmetic

open Finset Quadrature QuadratureFit
open VisitArithmetic VisitDenseArithmetic VisitController VisitTableArithmetic VisitHilbertSolve
open VisitGrid

noncomputable section

private theorem order_sq (p : ℕ) : (2^(2*p):ℕ) = (2^p)^2 := by
  rw [Nat.mul_comm 2 p, pow_mul]

private theorem p_le_order (p : ℕ) : p ≤ (2^p:ℕ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    have hh : 0 < (2^p:ℕ) := by positivity
    omega

def initialAtNodeRun (p : ℕ) (i j : Clock p) : Exec ℝ :=
  (nodeRun (2*p) i).thenDo fun v => initialCoeffRun (2*p) (gridN p) (2^p) j v

theorem initialAtNodeRun_exact (p : ℕ) (hp : 1 ≤ p) (i j : Clock p) :
    (initialAtNodeRun p i j).value = rootCoeff p (node ((2^p)^2) i) j := by
  have hm : 2 ≤ (2^p:ℕ) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hd : 2*(2^p)-2 < order (gridN p) := by
    rw [order_gridN p hp]
    have hh := Nat.mul_le_mul_right (2^p) hm
    rw [pow_two]
    omega
  simp only [initialAtNodeRun, Exec.thenDo, nodeRun_exact, order_sq]
  rw [rootCoeff_exact hp]
  exact initialCoeffRun_exact ((order_gridN p hp).trans (order_sq p).symm) hd (by positivity)
    ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩ _

theorem initialAtNodeRun_cost_poly (p : ℕ) (i j : Clock p) :
    (initialAtNodeRun p i j).tape.length ≤ 96*(2^p)^7 := by
  let M := (2^p:ℕ)
  have hm : 1 ≤ M := Nat.one_le_two_pow
  have hp : p ≤ M := p_le_order p
  have hN : 0 ≤ gridN p ∧ gridN p ≤ M^2 := by
    exact ⟨Nat.zero_le _, (Nat.sub_le ..).trans (Nat.div_le_self ..)⟩
  have hi : i.val ≤ M^2 := by exact Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ M^2 := by exact Nat.le_of_lt_succ j.isLt
  have hM2 : M ≤ M^2 := Nat.le_self_pow (by decide) _
  have hM4 : M^2 ≤ M^4 := Nat.pow_le_pow_right hm (by decide)
  have hM6 : M^4 ≤ M^6 := Nat.pow_le_pow_right hm (by decide)
  have hM7 : M^6 ≤ M^7 := Nat.pow_le_pow_right hm (by decide)
  have hs6 : 6*gridN p*j.val ≤ 6*M^4 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN.2) hj).trans_eq (by ring)
  have hs13 : gridN p*(6*gridN p*j.val+7) ≤ 13*M^6 := by
    have hh : 6*gridN p*j.val+7 ≤ 13*M^4 := by nlinarith only [hm, hs6, hM2, hM4]
    exact (Nat.mul_le_mul hN.2 hh).trans_eq (by ring)
  have hb1 : M*(6*(2*p)+gridN p*(6*gridN p*j.val+7)+4*j.val+M+11) ≤ 41*M^7 := by
    have hh : 6*(2*p)+gridN p*(6*gridN p*j.val+7)+4*j.val+M+11 ≤ 41*M^6 := by
      nlinarith only [hp,hs13,hj,hM2,hM4,hM6,hm]
    exact (Nat.mul_le_mul_left M hh).trans_eq (by ring)
  have hb2 : M*(M*(8*M+3)+4*M+3) ≤ 18*M^7 := by
    have h1 : M*(M*(8*M+3)+4*M+3) ≤ 18*M^3 := by
      have hu : M^2 ≤ M^3 := Nat.pow_le_pow_right hm (by decide)
      nlinarith only [hm,hM2,hu]
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide)))
  have hb3 : 3*(2*p)+3*i.val+2 + 4*M+3 ≤ 5*M^7 + 18*M^7 := by
    have h0 : 1 ≤ M^7 := by
      exact (show 1 ≤ M from hm).trans (Nat.le_self_pow (by decide) _)
    nlinarith only [hp,hi,hM2,hM4,hM6,hM7,h0]
  have hc := initialCoeffRun_cost_le (2*p) (gridN p) M j (nodeRun (2*p) i).value
  simp only [initialAtNodeRun, Exec.thenDo, List.length_append, nodeRun_cost]
  change 3*(2*p)+3*i.val+2 + (initialCoeffRun (2*p) (gridN p) M j (nodeRun (2*p) i).value).tape.length ≤ 96*M^7
  omega

def initialTableRun (p : ℕ) : Exec (List (List ℝ)) :=
  mapRun (fun i => mapRun (initialAtNodeRun p i) (List.finRange ((2^p)^2+1)))
    (List.finRange ((2^p)^2+1))

theorem initialTableRun_exact (p : ℕ) (hp : 1 ≤ p) :
    (initialTableRun p).value =
      (List.finRange ((2^p)^2+1)).map (fun i : Clock p =>
        (List.finRange ((2^p)^2+1)).map fun (j : Clock p) =>
          rootCoeff p (node ((2^p)^2) i) j) := by
  simp only [initialTableRun, mapRun_exact, initialAtNodeRun_exact p hp]

theorem initialTableRun_cost_le (p : ℕ) :
    (initialTableRun p).tape.length ≤ 96*(2^p)^7 * ((2^p)^2+1)^2 := by
  unfold initialTableRun
  let b := 96*(2^p)^7
  let s := List.finRange ((2^p)^2+1)
  have hsz : s.length = (2^p)^2+1 := List.length_finRange
  change (mapRun (fun i => mapRun (initialAtNodeRun p i) s) s).tape.length ≤ _
  exact (mapRun_cost_le _ s (s.length*b)
    (fun i _ => mapRun_cost_le _ s b (fun j _ => initialAtNodeRun_cost_poly p i j))).trans_eq
    (by rw [hsz]; unfold b; ring)

/-- Full initial fit coefficient setup, already padded, fits in n^4
arithmetic operations for the manuscript grid M≥16 and n=M^4. -/
theorem initialTableRun_n4 (p : ℕ) (hp : 4 ≤ p) :
    (initialTableRun p).tape.length ≤ ((2^p)^4:ℕ)^4 := by
  let M := (2^p:ℕ)
  have hm : 16 ≤ M := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    norm_num at hh
    exact hh
  have hm2 : M^2+1 ≤ 2*M^2 := by
    have hh : 0 < M^2 := Nat.pow_pos (by omega)
    omega
  have h384 : 384 ≤ M^5 := (show 384 ≤ 16^5 by decide).trans (Nat.pow_le_pow_left hm 5)
  calc
    _ ≤ 96*M^7*(M^2+1)^2 := initialTableRun_cost_le p
    _ ≤ 96*M^7*(2*M^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm2 2)
    _ = 384*M^11 := by ring
    _ ≤ M^5*M^11 := Nat.mul_le_mul_right _ h384
    _ = _ := by change M^5*M^11 = (M^4)^4; ring

end
end ColdStartV13.VisitInitialTableArithmetic
