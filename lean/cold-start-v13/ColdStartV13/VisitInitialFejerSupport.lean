import ColdStartV13.VisitInitialMarkedReadWeights

open private weightedEval_inj_on_degree from ColdStartV13.QuadratureFitTransfer

namespace ColdStartV13.VisitInitialFejerSupport
open Set Finset Polynomial
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer
open ColdStartV13.InitialRow ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitInitialMarkedReadWeights
noncomputable section

/-- The actual selected least squares polynomial for a basis vector
on a zero-weight Fejér node is identically zero. -/
theorem fit_single_zero {n M : ℕ} (hM : 2≤M) (hord : order n=M^2)
    (i : Grid n) (hi : fejer n i=0) :
    weightedFit n M (Pi.single i 1)=0 := by
  have hpack : pack n (Pi.single i 1)=0 := by
    ext j
    by_cases he : j=i
    · subst j
      simp [pack,hi]
    · simp [pack,Pi.single_eq_of_ne he]
  apply weightedEval_inj_on_degree hM hord (weightedFit_mem n M _) ((degreeLT ℝ M).zero_mem)
  rw [eval_weightedFit,hpack,map_zero,map_zero]

def activeRoots (p : ℕ) : Finset (Clock p) := (rootIndices p).toFinset

theorem mem_activeRoots {p : ℕ} (j : Clock p) :
    j∈activeRoots p ↔ j.val≠0 ∧ j.val≠(2^p)^2 := by
  simp [activeRoots,rootIndices]

theorem mass_zero_outside {p : ℕ} (hp : 1≤p) (j : Clock p) (hj : j∉activeRoots p) :
    fejer (gridN p) j=0 := by
  have h : j.val=0 ∨ j.val=(2^p)^2 := by
    simpa only [mem_activeRoots,not_and_or,not_not] using hj
  rcases h with h|h
  · rw [h]; exact (fejer_endpoint_zero (gridN p)).1
  · rw [h,←order_gridN p hp]; exact (fejer_endpoint_zero (gridN p)).2

theorem zero_column_fit {p : ℕ} (hp : 1≤p) (j : Clock p) (hj : j∉activeRoots p)
    (hj' : j.val<order (gridN p)+1) :
    weightedFit (gridN p) (2^p) (Pi.single (⟨j.val,hj'⟩ : Grid (gridN p)) 1)=0 := by
  have hM : 2≤2^p := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  exact fit_single_zero hM (order_gridN p hp) _ (mass_zero_outside hp j hj)

theorem root_matrix_zero_outside {p : ℕ} (hp : 1≤p) (i j : Clock p)
    (hj : j∉activeRoots p) : rootMatrix p i j=0 := by
  rw [rootMatrix,rootCoeff_exact hp]
  simp [ColdStartV13.InitialRow.coeff,zero_column_fit hp j hj]

theorem active_mark_weights {p : ℕ} (hp : 1≤p) (t : ℝ) (b : Bool)
    (j : Clock p) (hj : j∉activeRoots p) : weights p t b j=0 := by
  have hj' : j.val<order (gridN p)+1 := by rw [order_gridN p hp]; exact j.isLt
  have hz := zero_column_fit hp j hj hj'
  cases b <;> simp [weights,rate,initialWeight,hj',hz]

#print axioms root_matrix_zero_outside
#print axioms active_mark_weights
end
end ColdStartV13.VisitInitialFejerSupport
