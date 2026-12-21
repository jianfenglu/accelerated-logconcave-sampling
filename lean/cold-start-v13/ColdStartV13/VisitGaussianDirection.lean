import ColdStartV13.VisitProjectionWeights

/-!
# The direction of the implemented array projection is a unit vector

The physical weights charged by the executable sampler appear here
without substitutions: interior Fejér roots and Clenshaw--Curtis local
children. Squared mass decreases by at least one half per level.
-/

namespace ColdStartV13.VisitGaussianDirection

open VisitProjectionWeights VisitOuterArithmetic VisitGrid VisitController
open Finset Real

noncomputable section

def squares {α : Type*} (w : α → ℝ) (xs : List α) : ℝ :=
  (xs.map (fun x => (w x)^2)).sum

theorem squares_nonneg {α : Type*} (w : α → ℝ) (xs : List α) : 0 ≤ squares w xs := by
  exact List.sum_nonneg (by intro q hq; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq; positivity)

theorem squares_filter_le {α : Type*} (w : α → ℝ) (f : α → Bool) (xs : List α) :
    squares w (xs.filter f) ≤ squares w xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    by_cases h : f x <;>
      simp [squares, h] at ih ⊢ <;> linarith [sq_nonneg (w x)]

private theorem finRange_weight_square (m : ℕ) (w : ℕ → ℝ) :
    squares (fun i : Fin m => w i.val) (List.finRange m) = ∑ i ∈ range m, (w i)^2 := by
  unfold squares
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun i => (w i)^2) m

private theorem two_div_order_le_half {p : ℕ} (hp : 1 ≤ p) :
    (2:ℝ)/((2^p:ℕ)^2:ℕ) ≤ 1/2 := by
  have h2 : 2 ≤ (2^p:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have h4 := Nat.pow_le_pow_left h2 2
  have hr : 4 ≤ ((((2^p:ℕ)^2):ℕ):ℝ) := by exact_mod_cast h4
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem root_sq_le_half {p : ℕ} (hp : 1 ≤ p) :
    squares Prod.snd (rootWeights p) ≤ 1/2 := by
  unfold rootWeights
  rw [squares, List.map_map]
  change squares (fun i : Clock p => Quadrature.fejer (gridN p) i) (rootIndices p) ≤ _
  have h := squares_filter_le (fun i : Clock p => Quadrature.fejer (gridN p) i)
    (fun i : Clock p => decide (i.val ≠ 0 ∧ i.val ≠ (2^p)^2)) (List.finRange ((2^p)^2+1))
  apply h.trans
  rw [finRange_weight_square, ← order_gridN p hp]
  exact (Quadrature.fejer_sqMass _).trans (by rw [order_gridN p hp]; exact two_div_order_le_half hp)

theorem local_sq_le_half {p : ℕ} (hp : 1 ≤ p) :
    squares Prod.snd (localWeights p) ≤ 1/2 := by
  unfold localWeights
  rw [squares, List.map_map]
  change squares (fun i : Clock p => Quadrature.clenshawCurtis (gridN p) i) (List.finRange _) ≤ _
  rw [finRange_weight_square, ← order_gridN p hp]
  exact (Quadrature.clenshawCurtis_sqMass _).trans (by
    rw [order_gridN p hp]
    exact two_div_order_le_half hp)

theorem nextLevel_squares {p : ℕ} (ls : List (Clock p × ℝ)) (roots : List (WeightedPath p)) :
    squares Prod.snd (nextLevel ls roots) = squares Prod.snd roots*squares Prod.snd ls := by
  induction roots with
  | nil => simp [nextLevel, squares]
  | cons r rs ih =>
    have h :
        squares Prod.snd (ls.map (fun (i,v) => (Edge.output (p:=p) i.val::r.1,r.2*v))) =
        r.2^2*squares Prod.snd ls := by
      simp only [squares, List.map_map, Function.comp_def, mul_pow, List.sum_map_mul_left]
    change squares Prod.snd ((ls.map (fun (i,v) => (Edge.output (p:=p) i.val::r.1,r.2*v)))++
      nextLevel ls rs) = _
    simp only [squares, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    change squares Prod.snd _ + squares Prod.snd (nextLevel ls rs) =
      (r.2^2+squares Prod.snd rs)*squares Prod.snd ls
    rw [h, ih, add_mul]

theorem levels_sq_le {p : ℕ} (ls : List (Clock p × ℝ)) (h : squares Prod.snd ls ≤ 1/2)
    (k : ℕ) (xs : List (WeightedPath p)) :
    squares Prod.snd (weightLevels ls k xs) ≤ 2*squares Prod.snd xs := by
  induction k generalizing xs with
  | zero => simpa [weightLevels, squares] using (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (squares_nonneg Prod.snd xs))
  | succ k ih =>
    have hN := squares_nonneg Prod.snd xs
    have hL := mul_le_mul_of_nonneg_left h hN
    have hh := ih (nextLevel ls xs)
    rw [nextLevel_squares] at hh
    simp only [weightLevels, squares, List.map_append, List.sum_append]
    change squares Prod.snd xs + squares Prod.snd (weightLevels ls k (nextLevel ls xs)) ≤
      2*squares Prod.snd xs
    linarith

theorem physicalWeights_sq_le_one {p : ℕ} (hp : 1 ≤ p) (H : ℕ) :
    squares Prod.snd (physicalWeights p H) ≤ 1 := by
  unfold physicalWeights
  exact (levels_sq_le (localWeights p) (local_sq_le_half hp) _ _).trans
    (by linarith [root_sq_le_half hp])

theorem sampleLength_small (g₁ g₂ : ℝ) :
    0 ≤ sampleLength (1/16) g₁ g₂ ∧ sampleLength (1/16) g₁ g₂ ≤ 1/16 := by
  let E := (g₁^2+g₂^2)/2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hh : E/(1+E) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hr : √(E/(1+E)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hh
  change 0 ≤ (1/16/2)*(1+√(E/(1+E))) ∧ (1/16/2)*(1+√(E/(1+E))) ≤ 1/16
  constructor
  · positivity
  · linarith

theorem projectionDirection_unit (s : ℝ) (ws : List ℝ)
    (hS : s^2*(1+squares id ws) ≤ 1) :
    squares id (projectionDirection s ws) = 1 := by
  simp only [projectionDirection, squares, List.map_cons, List.map_append, List.map_map, List.sum_cons,
    List.sum_append, List.map_nil, List.sum_nil, Function.comp_def, id_eq, mul_pow]
  simp only [squares, id_eq] at hS
  rw [List.sum_map_mul_left, Real.sq_sqrt (sub_nonneg.mpr hS)]
  ring

theorem actualDirection_unit {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    squares id (projectionDirection (sampleLength (1/16) g₁ g₂)
      ((physicalWeights p H).map Prod.snd)) = 1 := by
  apply projectionDirection_unit
  have hA := physicalWeights_sq_le_one hp H
  have hB := squares_nonneg Prod.snd (physicalWeights p H)
  have h := sampleLength_small g₁ g₂
  change sampleLength (1/16) g₁ g₂ ^ 2 * (1 + squares id ((physicalWeights p H).map Prod.snd)) ≤ 1
  have ht : squares id ((physicalWeights p H).map Prod.snd) = squares Prod.snd (physicalWeights p H) := by
    simp [squares,List.map_map,Function.comp_def]
  rw [ht]
  have hs : sampleLength (1/16) g₁ g₂ ^ 2 ≤ (1/16:ℝ)^2 :=
    pow_le_pow_left₀ h.1 h.2 2
  exact (mul_le_mul hs (by linarith : 1+squares Prod.snd (physicalWeights p H) ≤ 2)
    (by linarith) (by positivity)).trans (by norm_num)

end
end ColdStartV13.VisitGaussianDirection
