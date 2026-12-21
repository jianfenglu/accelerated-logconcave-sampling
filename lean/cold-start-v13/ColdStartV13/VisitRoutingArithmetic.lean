import ColdStartV13.VisitPackedScope

/-!
# Exact arithmetic omitted from the uncharged controller routing

Stored reference lookup, fresh/local Gaussian draws, and output returns
are all recorded. Physical noise array slots are already conditioned
inputs and are *copied*, not treated as fresh draws. This distinction
matters for extending the wrapper to the outer algorithm.
-/

namespace ColdStartV13.VisitRoutingArithmetic

open Finset Real VisitArithmetic VisitDenseArithmetic VisitRuleArithmetic VisitController
open VisitPackedScope VisitStorageBridge VisitVectorArithmetic VisitLocalKernel VisitTableArithmetic
open VisitGrid VisitShift VisitScales

noncomputable section

def loadVector {d : ℕ} (op : VisitCost.ScalarOp) (x : Vec d) : Exec (Vec d) :=
  vectorize d (fun i => ⟨x i,[op]⟩)

theorem loadVector_exact {d : ℕ} (op : VisitCost.ScalarOp) (x : Vec d) :
    (loadVector op x).value = x := by
  rw [loadVector, vectorize_exact]

theorem loadVector_count {d : ℕ} (op : VisitCost.ScalarOp) (x : Vec d) :
    (loadVector op x).tape.length ≤ d := by
  exact (vectorize_cost_le _ _ 1 (fun _ => le_rfl)).trans_eq (mul_one _)

def taskEqRun (x y : Task) : Exec Bool := ⟨decide (x=y), [.compare]⟩

def gainRun {p d : ℕ} (noise : Noise p d) (cfg : Config p d) : Exec (Vec d) :=
  (taskEqRun cfg.task .auxiliary).thenDo fun aux =>
    if aux then loadVector .gaussian (noise cfg.path .auxiliary)
    else loadVector .copy (noise cfg.path .physical)

theorem gainRun_exact {p d : ℕ} (noise : Noise p d) (cfg : Config p d) :
    (gainRun noise cfg).value = readGain noise cfg := by
  cases h : cfg.task <;> simp [gainRun, taskEqRun, Exec.thenDo, readGain, h, loadVector_exact]

theorem gainRun_count {p d : ℕ} (noise : Noise p d) (cfg : Config p d) :
    (gainRun noise cfg).tape.length ≤ d+1 := by
  unfold gainRun
  simp only [Exec.thenDo, taskEqRun, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
  split
  · simpa [Nat.add_comm] using Nat.add_le_add_right (loadVector_count .gaussian (noise cfg.path .auxiliary)) 1
  · simpa [Nat.add_comm] using Nat.add_le_add_right (loadVector_count .copy (noise cfg.path .physical)) 1

def packedEntryRun {p d : ℕ} (scope : PackedScope p d) (aw : Addr p × ℝ) : Exec ℝ :=
  (scopeGetRun scope aw.1).thenDo fun found =>
    match found with
    | none => Exec.pure 0
    | some row => (opDiv aw.2 row.speed).thenDo fun t => opMul t t

theorem packedEntryRun_exact {p d : ℕ} (scope : PackedScope p d) (aw : Addr p × ℝ) :
    (packedEntryRun scope aw).value = (entrySqRun scope.abstract aw).value := by
  simp only [packedEntryRun, Exec.thenDo, scopeGetRun_exact, entrySqRun]
  cases hh : scope.abstract.getRow aw.1 <;> rfl

theorem packedEntryRun_count {p d : ℕ} (scope : PackedScope p d) (aw : Addr p × ℝ) (B : ℕ)
    (h : ∀ tab ∈ scope, tab.length ≤ B) :
    (packedEntryRun scope aw).tape.length ≤
      (entrySqRun scope.abstract aw).tape.length + (2*scope.length+6*B) := by
  simp only [packedEntryRun, Exec.thenDo, scopeGetRun_exact, entrySqRun, List.length_append]
  have hu := scopeGetRun_count scope aw.1 B h
  cases hh : scope.abstract.getRow aw.1 <;> simpa [Nat.add_comm] using
    Nat.add_le_add_right hu ((match scope.abstract.getRow aw.1 with
      | none => Exec.pure (0:ℝ)
      | some row => (opDiv aw.2 row.speed).thenDo fun t => opMul t t).tape.length)

def packedEntrySumRun {p d : ℕ} (scope : PackedScope p d) : List (Addr p × ℝ) → Exec ℝ
  | [] => Exec.pure 0
  | x::xs => (packedEntryRun scope x).thenDo fun y =>
      (packedEntrySumRun scope xs).thenDo fun z => opAdd y z

theorem packedEntrySumRun_exact {p d : ℕ} (scope : PackedScope p d) (xs : List (Addr p × ℝ)) :
    (packedEntrySumRun scope xs).value = (entrySqSumRun scope.abstract xs).value := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [packedEntrySumRun, entrySqSumRun, Exec.thenDo, opAdd, packedEntryRun_exact, ih]

theorem packedEntrySumRun_count {p d : ℕ} (scope : PackedScope p d) (xs : List (Addr p × ℝ)) (B : ℕ)
    (h : ∀ tab ∈ scope, tab.length ≤ B) :
    (packedEntrySumRun scope xs).tape.length ≤
      (entrySqSumRun scope.abstract xs).tape.length + xs.length*(2*scope.length+6*B) := by
  induction xs with
  | nil => simp [packedEntrySumRun, entrySqSumRun, Exec.pure]
  | cons x xs ih =>
    simp only [packedEntrySumRun, entrySqSumRun, Exec.thenDo, opAdd, List.length_append,
      List.length_cons, List.length_nil, Nat.add_mul, one_mul]
    have hx := packedEntryRun_count scope x B h
    omega

def packedShiftNormRun {p d : ℕ} (scope : PackedScope p d) (row : Stored p d) : Exec ℝ :=
  (packedEntrySumRun scope row.refs).thenDo fun t =>
    (opSqrt t).thenDo fun a => opDiv a row.radius

theorem packedShiftNormRun_exact {p d : ℕ} (scope : PackedScope p d) (row : Stored p d) :
    (packedShiftNormRun scope row).value = (shiftNormRun scope.abstract row).value := by
  simp only [packedShiftNormRun, shiftNormRun, Exec.thenDo, opSqrt, opDiv, packedEntrySumRun_exact]

theorem packedShiftNormRun_count {p d : ℕ} (scope : PackedScope p d) (row : Stored p d) (B : ℕ)
    (h : ∀ tab ∈ scope, tab.length ≤ B) :
    (packedShiftNormRun scope row).tape.length ≤
      (shiftNormRun scope.abstract row).tape.length + row.refs.length*(2*scope.length+6*B) := by
  simp only [packedShiftNormRun, shiftNormRun, Exec.thenDo, opSqrt, opDiv,
    List.length_append, List.length_cons, List.length_nil]
  have ht := packedEntrySumRun_count scope row.refs B h
  omega

def packedShiftScaleRun {p d : ℕ} (R σ₂ : ℝ) (scope : PackedScope p d) (row : Stored p d) : Exec ℝ :=
  (opMul R R).thenDo fun r2 =>
    (opSub 1 r2).thenDo fun η =>
      (opSqrt η).thenDo fun ω =>
        (opMul ω ω).thenDo fun ω2 =>
          (packedShiftNormRun scope row).thenDo fun D =>
            (opMul D D).thenDo fun D2 =>
              (opMul σ₂ D2).thenDo fun v =>
                (opSub ω2 v).thenDo fun b =>
                  (opSqrt b).thenDo fun t => opMul row.radius t

theorem packedShiftScaleRun_exact {p d : ℕ} (R σ₂ : ℝ) (scope : PackedScope p d) (row : Stored p d) :
    (packedShiftScaleRun R σ₂ scope row).value = (shiftScaleRun R σ₂ scope.abstract row).value := by
  simp only [packedShiftScaleRun, shiftScaleRun, Exec.thenDo, opMul, opSub, opSqrt,
    packedShiftNormRun_exact]

theorem packedShiftScaleRun_count {p d : ℕ} (R σ₂ : ℝ) (scope : PackedScope p d) (row : Stored p d)
    (B : ℕ) (h : ∀ tab ∈ scope, tab.length ≤ B) :
    (packedShiftScaleRun R σ₂ scope row).tape.length ≤
      (shiftScaleRun R σ₂ scope.abstract row).tape.length + row.refs.length*(2*scope.length+6*B) := by
  simp only [packedShiftScaleRun, shiftScaleRun, Exec.thenDo, opMul, opSub, opSqrt,
    List.length_append, List.length_cons, List.length_nil]
  have hz := packedShiftNormRun_count scope row B h
  omega

def packedShiftVectorRun {p d : ℕ} (R σ₂ : ℝ) (scope : PackedScope p d) (row : Stored p d)
    (refs : List (ℝ × Result d)) (N : Vec d) : Exec (Vec d) :=
  (packedShiftScaleRun R σ₂ scope row).thenDo fun a =>
    (accumulateRun refs).thenDo fun x => addNoiseRun x N a

theorem packedShiftVectorRun_exact {p d : ℕ} (R σ₂ : ℝ) (scope : PackedScope p d) (row : Stored p d)
    (refs : List (ℝ × Result d)) (N : Vec d) :
    (packedShiftVectorRun R σ₂ scope row refs N).value =
      (shiftVectorRun R σ₂ scope.abstract row refs N).value := by
  simp only [packedShiftVectorRun, shiftVectorRun, Exec.thenDo, packedShiftScaleRun_exact]

theorem packedShiftVectorRun_count {p d : ℕ} (R σ₂ : ℝ) (scope : PackedScope p d) (row : Stored p d)
    (refs : List (ℝ × Result d)) (N : Vec d) (B : ℕ) (h : ∀ tab ∈ scope, tab.length ≤ B) :
    (packedShiftVectorRun R σ₂ scope row refs N).tape.length ≤
      (shiftVectorRun R σ₂ scope.abstract row refs N).tape.length +
        row.refs.length*(2*scope.length+6*B) := by
  simp only [packedShiftVectorRun, shiftVectorRun, Exec.thenDo, packedShiftScaleRun_exact, List.length_append]
  have hh := packedShiftScaleRun_count R σ₂ scope row B h
  omega

def packedPrepareRun {p d : ℕ} (q L σ₂ : ℝ) (cfg : PackedConfig p d)
    (refs : List (ℝ × Result d)) (N G : Vec d) :
    Exec (Vec d × List (Stored p d)) :=
  (opMul cfg.row.radius cfg.row.speed).thenDo fun τ =>
    (ratioRun q τ).thenDo fun ρ =>
      (packedShiftVectorRun ρ σ₂ cfg.scope cfg.row refs N).thenDo fun S =>
        (mapRun (fillRowRun ρ L cfg.abstract S G) (allCube p)).thenDo fun table =>
          Exec.pure (S,table)

theorem packedPrepareRun_exact {p d : ℕ} (q L σ₂ : ℝ) (cfg : PackedConfig p d)
    (refs : List (ℝ × Result d)) (N G : Vec d) :
    (packedPrepareRun q L σ₂ cfg refs N G).value = (prepareRun q L σ₂ cfg.abstract refs N G).value := by
  simp only [packedPrepareRun, prepareRun, Exec.thenDo, packedShiftVectorRun_exact, PackedConfig.abstract]

theorem packedPrepareRun_count {p d : ℕ} (q L σ₂ : ℝ) (cfg : PackedConfig p d)
    (refs : List (ℝ × Result d)) (N G : Vec d) (B : ℕ) (h : ∀ tab ∈ cfg.scope, tab.length ≤ B) :
    (packedPrepareRun q L σ₂ cfg refs N G).tape.length ≤
      (prepareRun q L σ₂ cfg.abstract refs N G).tape.length +
        cfg.row.refs.length*(2*cfg.scope.length+6*B) := by
  simp only [packedPrepareRun, prepareRun, Exec.thenDo, Exec.pure, opMul, List.length_append,
    packedShiftVectorRun_exact, List.append_nil, List.length_cons, List.length_nil]
  have hcost := packedShiftVectorRun_count (ratioRun q (cfg.row.radius*cfg.row.speed)).value
    σ₂ cfg.scope cfg.row refs N B h
  exact (by
    simp only [PackedConfig.abstract]
    omega)

theorem outputWeightRun_exact {p : ℕ} (hp : 1 ≤ p) (i : Clock p) :
    (clenshawCurtisRun (2*p) (gridN p) i).value = outputWeight p i := by
  have h : Quadrature.order (gridN p) = 2^(2*p) := by
    rw [order_gridN p hp, Nat.mul_comm 2 p, pow_mul]
  exact clenshawCurtisRun_exact h

def returnRun {d : ℕ} (task : Task) (δ : ℝ) (G : Vec d) (children : List (ℝ × Result d)) : Exec (Vec d) :=
  (accumulateRun children).thenDo fun y =>
    (taskEqRun task .auxiliary).thenDo fun isAux =>
      if isAux then (opDiv 1 δ).thenDo fun inv =>
        vectorize d (fun i => (opMul inv (G i)).thenDo fun a => opSub (y i) a)
      else Exec.pure y

theorem returnRun_exact {d : ℕ} (task : Task) (δ : ℝ) (G : Vec d) (children : List (ℝ × Result d)) :
    (returnRun task δ G children).value =
      if task = .auxiliary then accumulate children - δ⁻¹ • G else accumulate children := by
  simp only [returnRun, Exec.thenDo, accumulateRun_exact, taskEqRun, decide_eq_true_eq]
  split
  · rw [vectorize_exact]
    funext i
    simp only [opDiv, opMul, opSub, one_div, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · rfl

theorem returnRun_count {d : ℕ} (task : Task) (δ : ℝ) (G : Vec d) (children : List (ℝ × Result d)) :
    (returnRun task δ G children).tape.length ≤ 2*d*children.length + 2*d+2 := by
  simp only [returnRun, Exec.thenDo, List.length_append, taskEqRun, List.length_cons, List.length_nil,
    decide_eq_true_eq]
  have hu := accumulateRun_cost_le children
  split
  · simp only [opDiv, List.length_append, List.length_cons, List.length_nil]
    have hc := vectorize_cost_le d
      (fun i => (opMul (1/δ) (G i)).thenDo fun a => opSub ((accumulateRun children).value i) a) 2
      (fun _ => le_rfl)
    dsimp only [Exec.thenDo] at hc
    omega
  · simp only [Exec.pure, List.length_nil]
    omega

end
end ColdStartV13.VisitRoutingArithmetic
