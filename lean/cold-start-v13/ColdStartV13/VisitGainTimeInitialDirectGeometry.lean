import ColdStartV13.VisitGainTimeInitialDirectHessBorel

/-! The exact square root of the genuine initial heat Hessian realizes
both literal K_* and the direct contraction on the same physical
clock and score. -/
namespace ColdStartV13.VisitGainTimeInitialDirectGeometry
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialHessianBorel
open ColdStartV13.VisitGainTimeInitialHessian (matrix)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_mem clipClock_eq)
open ColdStartV13.VisitMatrixKlein
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem geometry (C : Data d) (q : TestParam d) :
    let t := clipClock q.1
    let R := HessRoot C q
    let H := matrix C t (centre C (VisitGainTimeInitialDirectBorel.clipped q))
    (∀ z v : X,inner ℝ (R z) (R v)=inner ℝ (H z) v) ∧
      (∀z : X,‖R z‖^2=inner ℝ z (H z)) ∧ ‖R‖≤Real.sqrt C.a := by
  intro t R H
  obtain ⟨hS,_,hUp⟩ := VisitGainTimeInitialHessian.actual C (clipClock_mem q.1)
    (centre C (VisitGainTimeInitialDirectBorel.clipped q))
  change H.IsSymmetric at hS
  have hPos : ∀ z : X, 0 ≤ inner ℝ z (H z) := fun z => (hUp z).1
  have hR : R=spectralRoot H hS := rfl
  have hA : R.adjoint=R := by rw [hR,spectralRoot_adjoint]
  have hSq : R.comp R=H := by rw [hR]; exact spectralRoot_square H hS hPos
  have hPoint (w : X) : R (R w)=H w := congrArg (fun A : X→L[ℝ]X=>A w) hSq
  have hI (z v : X) : inner ℝ (R z) (R v)=inner ℝ (H z) v := by
    rw [←R.adjoint_inner_right,hA,hPoint]
    exact (hS z v).symm
  have hN (z : X) : ‖R z‖^2=inner ℝ z (H z) := by
    rw [←real_inner_self_eq_norm_sq,hI,real_inner_comm]
  refine ⟨hI,hN,?_⟩
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [hN,mul_pow,Real.sq_sqrt C.pars.1.le]
  exact (hUp v).2

#print axioms geometry
end
end ColdStartV13.VisitGainTimeInitialDirectGeometry
