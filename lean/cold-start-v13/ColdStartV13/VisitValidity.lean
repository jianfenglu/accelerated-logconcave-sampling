import ColdStartV13.VisitGrid
import ColdStartV13.VisitCost
import ColdStartV13.ForceTree
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Scoped rows, indexing and the actual variance subtraction of §5

A row stores the three data needed for the validity proof: radius,
speed and correction vector with its column speeds. The constructors
retain all old columns (even zero columns), then append one fresh block.
The `older` case models a reference to an already allocated row. The
normalised quadratic budget D is *proved*, not supplied in a constructor.

The only matrix estimate required by the grid and output constructors
is (local-size) from §4, explicitly an input for each new coefficient row.
This file does not supply that estimate, evaluate the local matrix, generate
the Gaussian variables, or bound the local arithmetic cost.
-/

namespace ColdStartV13.VisitValidity

open Real Precision VisitGrid VisitScales VisitShift InitialRow
open Quadrature QuadratureFit ForceTree

noncomputable section

structure Row where
  I : Type
  [index : Fintype I]
  r : ℝ
  δ : ℝ
  w : I → ℝ
  speed : I → ℝ

attribute [instance] Row.index

def initial (A K : ℕ) (i : Grid (gridIndex A K)) : Row :=
  let v := node (order (gridIndex A K)) i
  { I := Grid (gridIndex A K)
    r := √(1-(v/2)^2)
    δ := 1/2
    w := coeff (gridIndex A K) (M₀ A K) v
    speed := fun _ => 1/2 }

def Row.ρ (z : Row) (q : ℝ) := R q (z.r*z.δ)

def Row.localSize (z : Row) (q L C : ℝ) {p : ℕ} (a : Cube p → ℝ) :=
  normRow a ≤ C * (z.r*z.δ) / (z.ρ q ^ 2 * L)

/-- One append operation, common to the grid and the output copy.
Only the row speed changes when the copy is made. -/
def Row.append (z : Row) (q L : ℝ) {p : ℕ} (j : Cube p) (a : Cube p → ℝ)
    (output : Bool) : Row :=
  let ρ := z.ρ q
  let scales := scale p ρ L
  let r' := z.r * scales j
  { I := z.I ⊕ Cube p
    r := r'
    δ := if output then z.δ else V q (z.r*z.δ) / r'
    w := extend (retained ρ (tAt p ρ j)) z.w a
    speed := speeds z.speed q z.r z.δ scales }

/-- All possible row histories, given the §4 local-size estimate.
Here k counts descents, so a root has k=0 and k+1 is the paper's depth. -/
inductive Made (A K s : ℕ) (C : ℝ) : ℕ → Row → Prop
  | initial (i : Grid (gridIndex A K)) : Made A K s C 0 (VisitValidity.initial A K i)
  | older {k z} (old : Made A K s C k z) : Made A K s C (k+1) z
  | grid {k z} (old : Made A K s C k z) (j : Cube (s*A)) (a : Cube (s*A) → ℝ)
      (ha : z.localSize (q A K) (bits A K s) C a) :
      Made A K s C (k+1) (z.append (q A K) (bits A K s) j a false)
  | output {k z} (old : Made A K s C k z) (i : Clock (s*A)) (a : Cube (s*A) → ℝ)
      (ha : z.localSize (q A K) (bits A K s) C a) :
      Made A K s C (k+1) (z.append (q A K) (bits A K s) (outIndex i) a true)

structure Parameters (A K s : ℕ) (C : ℝ) : Prop where
  large : 16 ≤ K
  dyadic : K = 2^s
  exponent : 3 ≤ A
  cutoff : A^2 ≤ K
  lower : 2 ≤ C
  upper : 72*C ≤ K

variable {A K s k : ℕ} {C : ℝ} {z : Row}

theorem Parameters.p_pos (P : Parameters A K s C) : 1 ≤ s*A :=
  Nat.mul_pos (by have := exponent_ge_four P.large P.dyadic; omega)
    (by have := P.exponent; omega)

theorem Parameters.bits_sq (P : Parameters A K s C) : (K:ℝ)^2 ≤ bits A K s := by
  have he : K^2 ≤ bits A K s := Nat.le_mul_of_pos_right _ P.p_pos
  exact_mod_cast he

theorem Parameters.q_range (P : Parameters A K s C) : 0 < q A K ∧ q A K ≤ 1/2 := by
  have ha := P.exponent
  have hk := P.large
  have hn : 2 ≤ Precision.n A K :=
    (show 2 ≤ K by omega).trans ((Nat.le_self_pow (by omega : A ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  have ht := schedule_q (by omega) hn
  exact ⟨ht.1, ht.2.1⟩

theorem Parameters.bits_step (P : Parameters A K s C) (h : k+1 < K/2) :
    8*((k:ℝ)+1) ≤ bits A K s := by
  have hk : (16:ℝ) ≤ K := by exact_mod_cast P.large
  have hcast : (k:ℝ)+1 ≤ K := by exact_mod_cast (show k+1 ≤ K by omega)
  nlinarith [P.bits_sq]

private theorem ratio_range {r δ : ℝ} (P : Parameters A K s C)
    (row : InScope (q A K) k r δ) :
    0 < R (q A K) (r*δ) ∧ R (q A K) (r*δ) ≤ 1/2 := by
  obtain ⟨hp,hq⟩ := P.q_range
  obtain ⟨hr, _, hd, hc, _⟩ := row.bounds hp hq
  exact ⟨R_pos hp _, (one_step hp hq (by nlinarith : 0 < r*δ) hc).2.1⟩

theorem Made.ready (row : Made A K s C k z) (P : Parameters A K s C) (h : k < K/2) :
    Ready (q A K) (bits A K s) C k z.r z.δ z.w z.speed := by
  have hk : (16:ℝ) ≤ K := by exact_mod_cast P.large
  have hl : (2:ℝ) ≤ bits A K s := by nlinarith [P.bits_sq]
  have hc : 0 ≤ C := by linarith [P.lower]
  obtain ⟨hp,hq⟩ := P.q_range
  induction row with
  | initial i => exact scheduled_ready P.large P.dyadic P.exponent P.cutoff P.lower i
  | older _ ih => exact (ih (by omega)).older hc (by linarith)
  | @grid k z _ j a ha ih =>
    have hz := ih (by omega)
    obtain ⟨hr, hu⟩ := ratio_range P hz.scope
    exact hz.grid hp hq a (scale (s*A) (z.ρ (q A K)) (bits A K s))
      (scale_bounds hr hu hl) (geometry hr hu hl j) hc (P.bits_step h) ha
  | @output k z _ i a ha ih =>
    have hz := ih (by omega)
    obtain ⟨hr, hu⟩ := ratio_range P hz.scope
    have ho := hz.output hp hq a (scale (s*A) (z.ρ (q A K)) (bits A K s))
      (scale_bounds hr hu hl) hc (P.bits_step h) ha
    obtain ⟨hr', hw⟩ := out_copy P.p_pos i hr hu (bits A K s)
    simp only [Row.append, Row.ρ, ite_true, hr', hw]
    exact ho

/-- The actual Clenshaw–Curtis rule on the clock axis. -/
def weights (A K : ℕ) (i : Grid (gridIndex A K)) := clenshawCurtis (gridIndex A K) i

theorem variance_bound (P : Parameters A K s C) (n : ℕ) :
    0 ≤ noiseVariance (weights A K) n ∧ noiseVariance (weights A K) n ≤ 2 := by
  apply noiseVariance_bounds
  unfold sqMass weights
  rw [Fin.sum_univ_eq_sum_range (fun i => clenshawCurtis (gridIndex A K) i ^ 2)]
  apply (clenshawCurtis_sqMass _).trans
  have hm : K ≤ M₀ A K := Nat.le_self_pow (by have := P.exponent; omega) _
  have ho : 4 ≤ order (gridIndex A K) := by
    rw [grid_order P.large P.dyadic P.exponent]
    exact le_trans (by have := P.large; omega : 4 ≤ M₀ A K) (Nat.le_self_pow (by decide) _)
  have ho' : (4:ℝ) ≤ order (gridIndex A K) := by exact_mod_cast ho
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- The variance at the child is indexed by the number of edges left
below that child. The lower bound is uniform over all internal visits. -/
theorem Made.shift (row : Made A K s C k z) (P : Parameters A K s C) (h : k+1 < K/2) :
    D z.r z.w z.speed ≤ 1/4 ∧
    5/8 ≤ endpoint (z.ρ (q A K))^2 -
      noiseVariance (weights A K) (K/2-(k+2)) * D z.r z.w z.speed ^ 2 := by
  have hk : (16:ℝ) ≤ K := by exact_mod_cast P.large
  exact (row.ready P (by omega)).shift P.q_range.1 P.q_range.2
    (by linarith [P.lower]) (by linarith : 1 ≤ (K:ℝ)) P.upper P.bits_sq
    (by exact_mod_cast (show k ≤ K by omega)) (variance_bound P _).2

theorem Made.sizes (row : Made A K s C k z) (P : Parameters A K s C) (h : k < K/2) :
    (q A K)^K ≤ z.r ∧ z.r ≤ 1 ∧ 1/2 ≤ z.δ ∧ z.r*z.δ ≤ ((q A K)^16)⁻¹ ∧
      (q A K)^2 ≤ z.ρ (q A K) ∧ z.ρ (q A K) ≤ 1/2 := by
  have he : 2 ∣ K := dvd_trans (by decide : 2 ∣ 4) (four_dvd P.large P.dyadic)
  exact scheduled_row P.large (show 1 ≤ A by have := P.exponent; omega) he h
    (row.ready P h).scope

/-- Each actual appended grid block adds exactly one product of the
three grid sizes. Even padded zero entries are charged. -/
theorem Made.columns (row : Made A K s C k z) (P : Parameters A K s C) :
    Fintype.card z.I ≤ (k+1) * Fintype.card (Cube (s*A)) := by
  induction row with
  | initial i =>
    change Fintype.card (Grid (gridIndex A K)) ≤ (0+1) * Fintype.card (Cube (s*A))
    simp only [Grid, Cube, Clock, Axis, Fintype.card_prod, Fintype.card_fin, zero_add, one_mul]
    rw [grid_order P.large P.dyadic P.exponent, M₀_dyadic P.dyadic]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | older _ ih => exact ih.trans (Nat.mul_le_mul_right _ (by omega))
  | @grid k z _ j a _ ih =>
    change Fintype.card (z.I ⊕ Cube (s*A)) ≤ _
    rw [Fintype.card_sum, Nat.add_mul (k+1) 1, one_mul]
    exact Nat.add_le_add_right ih _
  | @output k z _ i a _ ih =>
    change Fintype.card (z.I ⊕ Cube (s*A)) ≤ _
    rw [Fintype.card_sum, Nat.add_mul (k+1) 1, one_mul]
    exact Nat.add_le_add_right ih _

/-- Inject every reference column and every output into disjoint slots
of the trace counter. Restricting to nonzero coefficients can only drop
calls. No operation-count claim is made for a particular memory layout. -/
theorem Made.slots (row : Made A K s C k z) (P : Parameters A K s C) (h : k < K/2) :
    Nonempty ((z.I ⊕ Clock (s*A)) ↪ VisitCost.Slot (M₀ A K) (K/2)) := by
  rw [M₀_dyadic P.dyadic]
  obtain ⟨e⟩ : Nonempty (z.I ↪ (Fin (K/2) × Cube (s*A))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (row.columns P).trans (Nat.mul_le_mul_right _ h)
  exact ⟨e.sumMap (Function.Embedding.refl _)⟩

/-- The physical path follows only the output copies, whose δ never
changes from the initial 1/2. -/
theorem Made.physical (row : Made A K s C k z) (P : Parameters A K s C)
    (h : k < K/2) (hd : z.δ = 1/2) : z.ρ (q A K) = (q A K)^2 := by
  have hz := (row.ready P h).scope
  rw [hd] at hz
  rw [Row.ρ, hd]
  exact hz.physical P.q_range.1 P.q_range.2

end

end ColdStartV13.VisitValidity
