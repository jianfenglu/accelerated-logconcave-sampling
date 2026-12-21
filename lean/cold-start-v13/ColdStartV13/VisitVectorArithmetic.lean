import ColdStartV13.VisitStorageBridge
import ColdStartV13.VisitTableArithmetic

/-!
# Counted coordinate arithmetic for §5 visits

After reference/output children return, their vector aggregation and
the local shift do not hide a dense d-by-d multiplication. All
independent vector coordinates use the same scalar arithmetic routine.
-/

namespace ColdStartV13.VisitVectorArithmetic

open Finset VisitArithmetic VisitDenseArithmetic VisitTableArithmetic VisitController VisitStorageBridge

noncomputable section

/-- Cell production generates its trace before returning the stored data. -/
def vectorize (d : ℕ) (f : Fin d → Exec ℝ) : Exec (Vec d) :=
  (tabulate (fun i => if h : i < d then f ⟨i,h⟩ else Exec.pure 0) d).thenDo fun v =>
    Exec.pure (fun i => readCell v i)

theorem vectorize_exact (d : ℕ) (f : Fin d → Exec ℝ) :
    (vectorize d f).value = fun i => (f i).value := by
  funext i
  simp only [vectorize, Exec.thenDo, Exec.pure, tabulate_at _ i.isLt, dite_eq_left i.isLt]

theorem vectorize_cost_le (d : ℕ) (f : Fin d → Exec ℝ) (b : ℕ)
    (h : ∀ i, (f i).tape.length ≤ b) : (vectorize d f).tape.length ≤ d*b := by
  simp only [vectorize, Exec.thenDo, Exec.pure, List.append_nil]
  apply tabulate_cost_le
  intro i hi
  rw [dite_eq_left hi]
  exact h ⟨i,hi⟩

def accumCoord {d : ℕ} (i : Fin d) : List (ℝ × Result d) → ℝ → Exec ℝ
  | [], z => Exec.pure z
  | p::ps, z =>
    (opMul p.1 (p.2.value i)).thenDo fun a =>
      (opAdd z a).thenDo fun b => accumCoord i ps b

theorem accumCoord_exact {d : ℕ} (i : Fin d) (xs : List (ℝ × Result d)) (z : Vec d) :
    (accumCoord i xs (z i)).value =
      (xs.foldl (fun y p => y+p.1 • p.2.value) z) i := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simpa only [accumCoord, Exec.thenDo, opMul, opAdd, List.foldl_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] using ih (z+x.1 • x.2.value)

theorem accumCoord_cost {d : ℕ} (i : Fin d) (xs : List (ℝ × Result d)) (z : ℝ) :
    (accumCoord i xs z).tape.length = 2*xs.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp [accumCoord, Exec.thenDo, opMul, opAdd, ih, Nat.mul_succ]

def accumulateRun {d : ℕ} (xs : List (ℝ × Result d)) : Exec (Vec d) :=
  vectorize d fun i => accumCoord i xs 0

theorem accumulateRun_exact {d : ℕ} (xs : List (ℝ × Result d)) :
    (accumulateRun xs).value = accumulate xs := by
  funext i
  rw [accumulateRun, vectorize_exact]
  exact accumCoord_exact i xs 0

theorem accumulateRun_cost_le {d : ℕ} (xs : List (ℝ × Result d)) :
    (accumulateRun xs).tape.length ≤ 2*d*xs.length := by
  exact (vectorize_cost_le _ _ _ (fun i => (accumCoord_cost i xs 0).le)).trans_eq (by ring)

def entrySqRun {p d : ℕ} (scope : Scope p d) (aw : Addr p × ℝ) : Exec ℝ :=
  match scope.getRow aw.1 with
  | none => Exec.pure 0
  | some row => (opDiv aw.2 row.speed).thenDo fun t => opMul t t

theorem entrySqRun_exact {p d : ℕ} (scope : Scope p d) (aw : Addr p × ℝ) :
    (entrySqRun scope aw).value = entrySq scope aw := by
  cases h : scope.getRow aw.1 <;> simp [entrySqRun, entrySq, h, Exec.thenDo, Exec.pure, opDiv, opMul, pow_two]

theorem entrySqRun_cost_le {p d : ℕ} (scope : Scope p d) (aw : Addr p × ℝ) :
    (entrySqRun scope aw).tape.length ≤ 2 := by
  unfold entrySqRun
  split <;> simp [Exec.thenDo, Exec.pure, opDiv, opMul]

def entrySqSumRun {p d : ℕ} (scope : Scope p d) : List (Addr p × ℝ) → Exec ℝ
  | [] => Exec.pure 0
  | x::xs => (entrySqRun scope x).thenDo fun y =>
      (entrySqSumRun scope xs).thenDo fun z => opAdd y z

theorem entrySqSumRun_exact {p d : ℕ} (scope : Scope p d) (xs : List (Addr p × ℝ)) :
    (entrySqSumRun scope xs).value = (xs.map (entrySq scope)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [entrySqSumRun, Exec.thenDo, opAdd, entrySqRun_exact, ih]

theorem entrySqSumRun_cost_le {p d : ℕ} (scope : Scope p d) (xs : List (Addr p × ℝ)) :
    (entrySqSumRun scope xs).tape.length ≤ 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [entrySqSumRun, Exec.thenDo, opAdd, List.length_append, List.length_cons, List.length_nil]
    have hx := entrySqRun_cost_le scope x
    omega

def shiftNormRun {p d : ℕ} (scope : Scope p d) (row : Stored p d) : Exec ℝ :=
  (entrySqSumRun scope row.refs).thenDo fun t =>
    (opSqrt t).thenDo fun z => opDiv z row.radius

theorem shiftNormRun_exact {p d : ℕ} (scope : Scope p d) (row : Stored p d) :
    (shiftNormRun scope row).value = shiftNorm scope row := by
  simp only [shiftNormRun, Exec.thenDo, opSqrt, opDiv, entrySqSumRun_exact, shiftNorm_sq_sum]

theorem shiftNormRun_cost_le {p d : ℕ} (scope : Scope p d) (row : Stored p d) :
    (shiftNormRun scope row).tape.length ≤ 3*row.refs.length+2 := by
  simp only [shiftNormRun, Exec.thenDo, opSqrt, opDiv, List.length_append, List.length_cons, List.length_nil]
  have ht := entrySqSumRun_cost_le scope row.refs
  omega

/-- The noise scale in (shift), charging the square root and every
arithmetical operation; sigma² is precomputed on `outputWeight`. -/
def shiftScaleRun {p d : ℕ} (R σ₂ : ℝ) (scope : Scope p d) (row : Stored p d) : Exec ℝ :=
  (opMul R R).thenDo fun r2 =>
    (opSub 1 r2).thenDo fun η =>
      (opSqrt η).thenDo fun ω =>
        (opMul ω ω).thenDo fun ω2 =>
          (shiftNormRun scope row).thenDo fun D =>
            (opMul D D).thenDo fun D2 =>
              (opMul σ₂ D2).thenDo fun v =>
                (opSub ω2 v).thenDo fun b =>
                  (opSqrt b).thenDo fun t => opMul row.radius t

theorem shiftScaleRun_exact {p d : ℕ} (R σ₂ : ℝ) (scope : Scope p d) (row : Stored p d) :
    (shiftScaleRun R σ₂ scope row).value =
      row.radius*Real.sqrt ((VisitShift.endpoint R)^2 - σ₂ * shiftNorm scope row^2) := by
  simp only [shiftScaleRun, Exec.thenDo, opMul, opSub, opSqrt, VisitShift.endpoint, pow_two,
    shiftNormRun_exact]

theorem shiftScaleRun_cost_le {p d : ℕ} (R σ₂ : ℝ) (scope : Scope p d) (row : Stored p d) :
    (shiftScaleRun R σ₂ scope row).tape.length ≤ 3*row.refs.length+11 := by
  simp only [shiftScaleRun, Exec.thenDo, opMul, opSub, opSqrt,
    List.length_append, List.length_cons, List.length_nil]
  have ht := shiftNormRun_cost_le scope row
  omega

def addNoiseRun {d : ℕ} (x y : Vec d) (a : ℝ) : Exec (Vec d) :=
  vectorize d fun i => (opMul a (y i)).thenDo fun v => opAdd (x i) v

theorem addNoiseRun_exact {d : ℕ} (x y : Vec d) (a : ℝ) :
    (addNoiseRun x y a).value = x + a • y := by
  rw [addNoiseRun, vectorize_exact]
  rfl

theorem addNoiseRun_cost_le {d : ℕ} (x y : Vec d) (a : ℝ) :
    (addNoiseRun x y a).tape.length ≤ 2*d := by
  exact (vectorize_cost_le _ _ (2:ℕ) (fun _ => le_rfl)).trans_eq (by ring)

def shiftVectorRun {p d : ℕ} (R σ₂ : ℝ) (scope : Scope p d) (row : Stored p d)
    (refs : List (ℝ × Result d)) (N : Vec d) : Exec (Vec d) :=
  (shiftScaleRun R σ₂ scope row).thenDo fun a =>
    (accumulateRun refs).thenDo fun x => addNoiseRun x N a

theorem shiftVectorRun_exact {p d : ℕ} (R σ₂ : ℝ) (scope : Scope p d) (row : Stored p d)
    (refs : List (ℝ × Result d)) (N : Vec d) :
    (shiftVectorRun R σ₂ scope row refs N).value = accumulate refs +
      (row.radius*Real.sqrt ((VisitShift.endpoint R)^2 - σ₂*shiftNorm scope row^2)) • N := by
  simp only [shiftVectorRun, Exec.thenDo, addNoiseRun_exact, accumulateRun_exact, shiftScaleRun_exact]

theorem shiftVectorRun_cost_le {p d : ℕ} (R σ₂ : ℝ) (scope : Scope p d) (row : Stored p d)
    (refs : List (ℝ × Result d)) (N : Vec d) :
    (shiftVectorRun R σ₂ scope row refs N).tape.length ≤ 3*row.refs.length+11 + 2*d*(refs.length+1) := by
  simp only [shiftVectorRun, Exec.thenDo, List.length_append]
  have h1 := shiftScaleRun_cost_le R σ₂ scope row
  have h2 := accumulateRun_cost_le refs
  have h3 := addNoiseRun_cost_le (accumulateRun refs).value N (shiftScaleRun R σ₂ scope row).value
  rw [Nat.mul_add, mul_one]
  omega

/-- The two weighted additions generating y in (extend). t/varpi and
rθ are supplied as the already evaluated geometric scalars. -/
def affineCenterRun {d : ℕ} (y S G : Vec d) (fraction angle : ℝ) : Exec (Vec d) :=
  (addNoiseRun y S fraction).thenDo fun z => addNoiseRun z G angle

theorem affineCenterRun_exact {d : ℕ} (y S G : Vec d) (fraction angle : ℝ) :
    (affineCenterRun y S G fraction angle).value = y+fraction • S+angle • G := by
  simp only [affineCenterRun, Exec.thenDo, addNoiseRun_exact]

theorem affineCenterRun_cost_le {d : ℕ} (y S G : Vec d) (fraction angle : ℝ) :
    (affineCenterRun y S G fraction angle).tape.length ≤ 4*d := by
  simp only [affineCenterRun, Exec.thenDo, List.length_append]
  exact (add_le_add (addNoiseRun_cost_le y S fraction)
    (addNoiseRun_cost_le (addNoiseRun y S fraction).value G angle)).trans_eq (by ring)

end
end ColdStartV13.VisitVectorArithmetic
