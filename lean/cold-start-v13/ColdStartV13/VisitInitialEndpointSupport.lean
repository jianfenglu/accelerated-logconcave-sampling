import ColdStartV13.VisitInitialSupportedFibre

namespace ColdStartV13.VisitInitialEndpointSupport
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.Quadrature ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitInitialSupportedFibre
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
noncomputable section

def terminal (p : ℕ) : Clock p := Fin.last ((2^p)^2)

theorem terminal_node (p : ℕ) : node ((2^p)^2) (terminal p)=1 := by
  have hp : ((2:ℝ)^p)^2≠0 := by positivity
  have h : angle ((2^p)^2) (terminal p)=Real.pi := by
    simp only [terminal,angle,Fin.val_last,Nat.cast_pow]
    field_simp
  rw [node,h,Real.cos_pi]
  norm_num

theorem terminal_not_active (p : ℕ) : terminal p∉activeRoots p := by
  rw [mem_activeRoots]
  exact fun h=>h.2 rfl

theorem nonzero_eq_insert_active (p : ℕ) :
    (Finset.univ.erase (0:Clock p))=insert (terminal p) (activeRoots p) := by
  ext j
  simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_insert,mem_activeRoots]
  have h0 : (j=0) ↔ j.val=0 := by
    constructor
    · rintro rfl
      simp
    · intro h
      exact Fin.ext h
  have hlast : (j=terminal p) ↔ j.val=(2^p)^2 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact Fin.ext h
  change (¬j=0) ↔ j=terminal p ∨ (j.val≠0 ∧ j.val≠(2^p)^2)
  rw [h0,hlast]
  have hp : ((2:ℕ)^p)^2≠0 := by positivity
  omega

variable {ι : Type} [Fintype ι] {p : ℕ} {q L : ℝ}

/-- The last row in the sharpened initial mark energy is exactly the
already budgeted B_c output, not an unpriced additional row. -/
theorem terminal_is_continuous (F : Frame p q L (V ι)) (x z : V ι) :
    F.rootSolve x z (terminal p)=x+(1/2:ℝ) • B F (1/2) x z := by
  have h := initial_at_node F (identityReads p (V ι)) (x,z) (terminal p)
  rw [terminal_node] at h
  simpa [B,identityReads,show (2:ℝ)*(1/2)=1 by norm_num] using h.symm

theorem supportedE_eq_active_and_Bc (μ : Measure (V ι)) (F : Frame p q L (V ι)) (x z v : V ι) :
    supportedE μ F x z v =
      (∑ j ∈ activeRoots p,smoothHessian μ (rootRadius p j) (F.rootSolve x z j) v v) +
      smoothHessian μ (Real.sqrt (1-(1/2:ℝ)^2)) (x+(1/2:ℝ) • B F (1/2) x z) v v := by
  unfold supportedE
  rw [nonzero_eq_insert_active,Finset.sum_insert (terminal_not_active p),terminal_is_continuous]
  have hr : rootRadius p (terminal p) = Real.sqrt (1-(1/2:ℝ)^2) := by
    simp [rootRadius,terminal_node]
  rw [hr,add_comm]

#print axioms supportedE_eq_active_and_Bc
end
end ColdStartV13.VisitInitialEndpointSupport
