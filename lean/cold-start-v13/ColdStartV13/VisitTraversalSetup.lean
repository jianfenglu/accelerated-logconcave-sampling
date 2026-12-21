import ColdStartV13.VisitChargedController
import ColdStartV13.VisitInitialTableArithmetic

/-!
# Executable root materialization and comparison-variance setup

This module fills the actual packed root block from the counted initial
coefficient matrix. It also builds and caches the Clenshaw–Curtis squared
mass and the complete variance prefix for a traversal.
-/

namespace ColdStartV13.VisitTraversalSetup

open Finset Real VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic
open VisitTableArithmetic VisitVectorArithmetic VisitRuleArithmetic VisitDenseArithmetic
open VisitInitialTableArithmetic VisitGrid

noncomputable section

def squareSumRun (w : ℕ → ℝ) (len : ℕ) : Exec ℝ :=
  sumRun (fun i => opMul (w i) (w i)) len

theorem squareSumRun_exact (w : ℕ → ℝ) (len : ℕ) :
    (squareSumRun w len).value = ∑ i ∈ range len, (w i)^2 := by
  simp only [squareSumRun, sumRun_exact, opMul, pow_two]

theorem squareSumRun_cost (w : ℕ → ℝ) (len : ℕ) :
    (squareSumRun w len).tape.length = 2*len := by
  simp [squareSumRun, sumRun_count, opMul]
  omega

def weightsRun (p : ℕ) : Exec (Array ℝ) :=
  tabulate (clenshawCurtisRun (2*p) (gridN p)) ((2^p)^2+1)

theorem weightsRun_exact {p : ℕ} (hp : 1 ≤ p) (i : Clock p) :
    readCell (weightsRun p).value i = outputWeight p i := by
  rw [weightsRun, tabulate_at _ i.isLt, outputWeightRun_exact hp i]

def sqMassRun (p : ℕ) : Exec ℝ :=
  (weightsRun p).thenDo fun w => squareSumRun (readCell w) ((2^p)^2+1)

theorem sqMassRun_exact {p : ℕ} (hp : 1 ≤ p) :
    (sqMassRun p).value = ForceTree.sqMass (outputWeight p) := by
  simp only [sqMassRun, Exec.thenDo, squareSumRun_exact, ForceTree.sqMass]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (readCell (weightsRun p).value i)^2)]
  exact sum_congr rfl fun i _ => by rw [weightsRun_exact hp i]

def varianceTerm (mass : ℝ) : ℕ → Exec ℝ
  | 0 => Exec.pure 0
  | k+1 => (varianceTerm mass k).thenDo fun v =>
      (opMul mass v).thenDo fun t => opAdd 1 t

theorem varianceTerm_exact {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (varianceTerm (sqMassRun p).value k).value = ForceTree.noiseVariance (outputWeight p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sqMassRun_exact hp] at ih
    simp only [varianceTerm, Exec.thenDo, opMul, opAdd, ih, sqMassRun_exact hp, ForceTree.noiseVariance]

theorem varianceTerm_count (mass : ℝ) (k : ℕ) :
    (varianceTerm mass k).tape.length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [varianceTerm, Exec.thenDo, opMul, opAdd, ih, Nat.mul_succ]

def varianceRun (p H : ℕ) : Exec (Array ℝ) :=
  (sqMassRun p).thenDo fun mass => tabulate (varianceTerm mass) H

theorem varianceRun_exact {p H : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : k < H) :
    readCell (varianceRun p H).value k = ForceTree.noiseVariance (outputWeight p) k := by
  simp only [varianceRun, Exec.thenDo, tabulate_at _ hk, varianceTerm_exact hp]

theorem varianceRun_count_le (p H : ℕ) :
    (varianceRun p H).tape.length ≤
      (((2^p)^2:ℕ)+1)*(6*p+gridN p*(6*gridN p*(2^p)^2+7)+(2^p)^2+11) + 2*H^2 := by
  simp only [varianceRun, sqMassRun, Exec.thenDo, List.length_append, squareSumRun_cost]
  have hw : (weightsRun p).tape.length ≤
      (((2^p)^2:ℕ)+1)*(6*p+gridN p*(6*gridN p*(2^p)^2+7)+(2^p)^2+9) := by
    apply tabulate_cost_le
    intro i hi
    have hh := clenshawCurtisRun_cost_le (2*p) (gridN p) i
    have hm := Nat.mul_le_mul_left (6*gridN p) (Nat.le_of_lt_succ hi)
    have hg := Nat.mul_le_mul_left (gridN p) (Nat.add_le_add_right hm 7)
    omega
  have hv : (tabulate (varianceTerm (sqMassRun p).value) H).tape.length ≤ 2*H^2 := by
    exact (tabulate_cost_le _ H (2*H) (fun i hi => by rw [varianceTerm_count]; omega)).trans_eq (by ring)
  change (weightsRun p).tape.length+2*(((2^p)^2:ℕ)+1) +
    (tabulate (varianceTerm (sqMassRun p).value) H).tape.length ≤ _
  exact (Nat.add_le_add (Nat.add_le_add_right hw _) hv).trans_eq (by ring)

def rootRowRun {p d : ℕ} (X Z : Vec d) (i : Clock p) (coeffs : List ℝ) :
    Exec (Stored p d) :=
  (nodeRun (2*p) i).thenDo fun v =>
    (opDiv v 2).thenDo fun t =>
      (addNoiseRun X Z t).thenDo fun y =>
        (opMul t t).thenDo fun t2 =>
          (opSub 1 t2).thenDo fun b =>
            (opSqrt b).thenDo fun r =>
              Exec.pure ⟨y,r,1/2,
                ((List.finRange ((2^p)^2+1)).map (fun j : Clock p => (0, Sum.inl j))).zip coeffs⟩

private theorem orderSq (p : ℕ) : (2^(2*p):ℕ) = (2^p)^2 := by rw [Nat.mul_comm 2 p, pow_mul]

theorem rootRowRun_exact {p d : ℕ} (X Z : Vec d) (i : Clock p) :
    (rootRowRun X Z i ((List.finRange ((2^p)^2+1)).map (fun j : Clock p =>
      rootCoeff p (Quadrature.node ((2^p)^2) i) j))).value = initialStored X Z i := by
  simp only [rootRowRun, Exec.thenDo, Exec.pure, nodeRun_exact, orderSq, addNoiseRun_exact, opDiv,
    opMul, opSub, opSqrt, initialStored, zip_map_same, pow_two]

theorem rootRowRun_count {p d : ℕ} (X Z : Vec d) (i : Clock p) (coeffs : List ℝ) :
    (rootRowRun X Z i coeffs).tape.length ≤ 6*p+3*i.val+6+2*d := by
  simp only [rootRowRun, Exec.thenDo, Exec.pure, nodeRun_cost, opDiv, opMul, opSub, opSqrt,
    List.length_append, List.length_cons, List.length_nil]
  have hh := addNoiseRun_cost_le X Z ((nodeRun (2*p) i).value/2)
  omega

def rootSetupRun (p : ℕ) {d : ℕ} (X Z : Vec d) : Exec (PackedTable p d) :=
  (initialTableRun p).thenDo fun table =>
    mapRun (fun v : Clock p × List ℝ =>
      (rootRowRun X Z v.1 v.2).thenDo fun row => Exec.pure (Sum.inl v.1,row))
      ((List.finRange ((2^p)^2+1)).zip table)

theorem rootSetupRun_exact (p : ℕ) {d : ℕ} (hp : 1 ≤ p) (X Z : Vec d) :
    (rootSetupRun p X Z).value = rootBlock X Z := by
  let is := List.finRange ((2^p)^2+1)
  have hz := zip_map_same is id (fun i : Clock p => is.map fun j => rootCoeff p (Quadrature.node ((2^p)^2) i) j)
  rw [List.map_id] at hz
  simp only [rootSetupRun, Exec.thenDo, Exec.pure, initialTableRun_exact p hp, mapRun_exact]
  change (is.zip (is.map _)).map _ = _
  rw [hz, List.map_map]
  simp [rootRowRun_exact, rootBlock, Function.comp_def, is]

theorem rootSetupRun_count_le (p : ℕ) {d : ℕ} (hp : 4 ≤ p) (X Z : Vec d) :
    (rootSetupRun p X Z).tape.length ≤ ((2^p)^4:ℕ)^4 +
       ((2^p)^2+1)*(6*p+3*(2^p)^2+6+2*d) := by
  have ht := initialTableRun_n4 p hp
  simp only [rootSetupRun, Exec.thenDo, List.length_append]
  apply Nat.add_le_add ht
  apply (mapRun_cost_le _ _ (6*p+3*(2^p)^2+6+2*d) ?_).trans
  · rw [List.length_zip, List.length_finRange]
    exact Nat.mul_le_mul_right _ (min_le_left _ _)
  · intro v _
    have hv := Nat.le_of_lt_succ v.1.isLt
    simp only [Exec.pure, List.append_nil]
    change (rootRowRun X Z v.1 v.2).tape.length ≤ 6*p+3*(2^p)^2+6+2*d
    exact (rootRowRun_count X Z v.1 v.2).trans (by omega)

end
end ColdStartV13.VisitTraversalSetup
