import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Pathwise cost of the §5 recursive visits

A trace records the calls that actually took place, not just the physical
force tree. A reference to the same row from two different parents incurs two
costs. Each parent has a slot for every row of every possible in-scope table,
and a disjoint slot for each output copy. Unused slots cost no recursive call.
This includes prefixes such as the final decoder, which stops before a query.

This is a counting theorem, not the sampler implementation. In particular
the proof that the real sampler emits such a trace, validity of its numerical
shifts, and its local scalar cost bound are separate obligations. No scalar
cost hypothesis is needed for the gradient count.
-/

namespace ColdStartV13.VisitCost

/-- The labels charge individual scalar operations, not vector operations.
A trace forgets register addresses, operands, and the Gaussian values drawn. -/
inductive ScalarOp where
  | copy | add | sub | mul | div | compare | sqrt | gaussian

/-- The initial grid omits its endpoints. Here M = M₀ and n = M⁴. -/
abbrev Root (M : ℕ) := Fin (M ^ 2 - 1)

/-- Keep distinct labels even when two local observations coincide.
The smaller initial table can be padded to this row size. -/
abbrev Row (M : ℕ) := Fin (M ^ 2 + 1) × Fin (M + 1) × Fin (M + 1)

/-- At most H tables in scope; output copies are *additional* calls. -/
abbrev Slot (M H : ℕ) := (Fin H × Row M) ⊕ Fin (M ^ 2 + 1)

/-- Height counts edges remaining, so a root has height H−1.
Every recursive call decreases the height, including references to old
rows. The terminal flag is false for a stop before evaluating the gradient. -/
inductive Visit (M H : ℕ) : ℕ → Type
  | terminal (ops : List ScalarOp) (query : Bool) : Visit M H 0
  | branch {k : ℕ} (ops : List ScalarOp) (active : Finset (Slot M H))
      (child : active → Visit M H k) : Visit M H (k+1)

/-- Scalar work for conditioning/projection can be charged at the
corresponding nodes. Work not charged to a node goes in `setup`. -/
structure Traversal (M H : ℕ) where
  setup : List ScalarOp
  active : Finset (Root M)
  root : active → Visit M H (H-1)

variable {M H k : ℕ}

/-- Varying the node charge gives the number of calls, gradient queries,
or scalar operations. There are no gradient queries at internal nodes. -/
def Visit.cost (charge : List ScalarOp → Bool → ℕ) :
    {k : ℕ} → Visit M H k → ℕ
  | _, .terminal ops query => charge ops query
  | _, .branch ops _ child => charge ops false + ∑ i, (child i).cost charge

def Traversal.cost (charge : List ScalarOp → Bool → ℕ) (t : Traversal M H) : ℕ :=
  charge t.setup false + ∑ i, (t.root i).cost charge

def Visit.within (charge : List ScalarOp → Bool → ℕ) (limit : ℕ) :
    {k : ℕ} → Visit M H k → Prop
  | _, .terminal ops query => charge ops query ≤ limit
  | _, .branch ops _ child => charge ops false ≤ limit ∧ ∀ i, (child i).within charge limit

def Traversal.within (charge : List ScalarOp → Bool → ℕ) (limit : ℕ)
    (t : Traversal M H) : Prop :=
  charge t.setup false ≤ limit ∧ ∀ i, (t.root i).within charge limit

theorem Visit.within_all (v : Visit M H k) (charge : List ScalarOp → Bool → ℕ)
    (b : ℕ) (h : ∀ ops flag, charge ops flag ≤ b) : v.within charge b := by
  induction v with
  | terminal ops flag => exact h ops flag
  | branch ops _ _ ih =>
    rw [Visit.within]
    exact ⟨h ops false, ih⟩

/-- One slot for the current node, plus explicit recursive slots. -/
def fan (M H : ℕ) : ℕ := 1 + H * ((M^2+1) * ((M+1)*(M+1))) + (M^2+1)

theorem slot_count : 1 + Fintype.card (Slot M H) = fan M H := by
  simp [Slot, Row, Fintype.card_prod, fan, Nat.add_assoc]

private theorem charge_add_sum {I : Type} [Fintype I] (s : Finset I)
    (hI : 1 + Fintype.card I ≤ fan M H)
    {a b : ℕ} (ha : a ≤ b * fan M H ^ k)
    (f : s → ℕ) (hf : ∀ i, f i ≤ b * fan M H ^ k) :
    a + ∑ i, f i ≤ b * fan M H ^ (k+1) := by
  have hc : 1 + Fintype.card s ≤ fan M H := by
    rw [Fintype.card_coe]
    exact (Nat.add_le_add_left s.card_le_univ 1).trans hI
  have hsum := Finset.sum_le_card_nsmul Finset.univ f (b * fan M H ^ k)
    (fun i _ => hf i)
  rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
  calc
    _ ≤ b * fan M H ^ k + Fintype.card s * (b * fan M H ^ k) :=
      Nat.add_le_add ha hsum
    _ = (1 + Fintype.card s) * (b * fan M H ^ k) := by ring
    _ ≤ fan M H * (b * fan M H ^ k) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

private theorem unit_le (b k : ℕ) : b ≤ b * fan M H ^ k := by
  exact Nat.le_mul_of_pos_right b (Nat.pow_pos (by unfold fan; omega))

theorem Visit.cost_bound (v : Visit M H k)
    (charge : List ScalarOp → Bool → ℕ) (b : ℕ)
    (hv : v.within charge b) : v.cost charge ≤ b * fan M H ^ k := by
  induction v with
  | terminal ops flag =>
    simpa only [Visit.within, Visit.cost, pow_zero, mul_one] using hv
  | @branch k ops active child ih =>
    rw [Visit.within] at hv
    rw [Visit.cost]
    exact charge_add_sum active slot_count.le
      (hv.1.trans (unit_le b k)) _ (fun i => ih i (hv.2 i))

theorem Traversal.cost_bound (t : Traversal M H) (hH : 0 < H)
    (charge : List ScalarOp → Bool → ℕ) (b : ℕ)
    (ht : t.within charge b) : t.cost charge ≤ b * fan M H ^ H := by
  have hr : 1 + Fintype.card (Root M) ≤ fan M H := by
    simp only [Root, Fintype.card_fin, fan]
    omega
  have h := charge_add_sum t.active hr
    (ht.1.trans (unit_le b (H-1)))
    (fun i => (t.root i).cost charge)
    (fun i => (t.root i).cost_bound charge b (ht.2 i))
  rw [Nat.sub_add_cancel hH] at h
  exact h

def queries (_ : List ScalarOp) (flag : Bool) : ℕ := flag.toNat

def scalars (ops : List ScalarOp) (_ : Bool) : ℕ := ops.length

theorem Traversal.queries_le (t : Traversal M H) (hH : 0 < H) :
    t.cost queries ≤ fan M H ^ H := by
  have h : ∀ ops flag, queries ops flag ≤ 1 := by
    intro ops flag
    cases flag <;> simp [queries]
  simpa only [one_mul] using t.cost_bound hH queries 1
    ⟨h _ _, fun i => (t.root i).within_all queries 1 h⟩

/-- A coarse absolute constant, using only M≥1 and 1≤H≤K. -/
theorem fan_le {K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hH : H ≤ K) :
    fan M H ≤ 11 * K * M ^ 4 := by
  have hm : 1 ≤ M ^ 2 := Nat.pow_pos hM
  have hm2 : M ^ 2 + 1 ≤ 2 * M ^ 2 := by omega
  have hm1 : M + 1 ≤ 2 * M := by omega
  have hs : M ^ 2 ≤ K * M ^ 4 :=
    (Nat.pow_le_pow_right hM (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ hK)
  have ht : H * ((M^2+1) * ((M+1)*(M+1))) ≤ 8 * K * M ^ 4 := by
    calc
      _ ≤ K * ((2 * M^2) * ((2*M)*(2*M))) :=
        Nat.mul_le_mul hH (Nat.mul_le_mul hm2 (Nat.mul_le_mul hm1 hm1))
      _ = _ := by ring
  unfold fan
  rw [show 11*K*M^4 = 8*K*M^4 + 3*(K*M^4) by ring]
  omega

/-- Since (11K)² ≤ M⁴ for K≥11 and M≥K, two levels cost ≤ n³.
For the dyadic schedule K≥11, K is divisible by four and H=K/2. -/
theorem fan_pow_le {K A : ℕ} (hK : 11 ≤ K) (hdiv : K % 4 = 0) (hA : 1 ≤ A) :
    fan (K^A) (K/2) ^ (K/2) ≤ ((K^A)^4) ^ (3*(K/4)) := by
  have hk : 1 ≤ K := by omega
  have hM : K ≤ K^A := Nat.le_self_pow (by omega) _
  have hf := fan_le (hk.trans hM) hk (show K/2 ≤ K by omega)
  have hb : 11 * K ≤ (K^A)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hK.trans hM) hM
  have hc : fan (K^A) (K/2) ^ 2 ≤ ((K^A)^4) ^ 3 := by
    calc
      _ ≤ ((K^A)^2 * (K^A)^4)^2 :=
        Nat.pow_le_pow_left (hf.trans (Nat.mul_le_mul_right _ hb)) _
      _ = _ := by ring
  calc
    _ = (fan (K^A) (K/2) ^ 2) ^ (K/4) := by
      rw [← pow_mul, show 2 * (K/4) = K/2 by omega]
    _ ≤ (((K^A)^4) ^ 3) ^ (K/4) := Nat.pow_le_pow_left hc _
    _ = _ := (pow_mul _ _ _).symm

/-- A stronger integer exponent K−2 in place of K−3/2. The scalar
hypothesis charges d·n^C *locally*, not for a whole subtree. -/
theorem traversal_bound {K A d C : ℕ} (hK : 11 ≤ K) (hdiv : K % 4 = 0)
    (hA : 1 ≤ A) (hc : C + 2 ≤ K/4)
    (t : Traversal (K^A) (K/2)) (ht : t.within scalars (d * ((K^A)^4)^C)) :
    t.cost queries ≤ ((K^A)^4) ^ (K-2) ∧
    t.cost scalars ≤ d * ((K^A)^4) ^ (K-2) := by
  have hh : 0 < K/2 := by omega
  have hn : 0 < (K^A)^4 := Nat.pow_pos (Nat.pow_pos (by omega))
  have hf := fan_pow_le hK hdiv hA
  refine ⟨((t.queries_le hh).trans hf).trans (Nat.pow_le_pow_right hn (by omega)), ?_⟩
  calc
    _ ≤ d * ((K^A)^4)^C * fan (K^A) (K/2) ^ (K/2) := t.cost_bound hh scalars _ ht
    _ ≤ d * ((K^A)^4)^C * ((K^A)^4) ^ (3*(K/4)) := Nat.mul_le_mul_left _ hf
    _ = d * ((K^A)^4) ^ (C+3*(K/4)) := by rw [pow_add, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))

end ColdStartV13.VisitCost
