import ColdStartV13.VisitMatrixOUDrop

/-! Uniform compact bounds used in the true regularized OU entropy transfer. -/
namespace ColdStartV13.VisitMatrixBounds

open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap Set
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitRidgeContinuity
open scoped RealInnerProductSpace Topology
noncomputable section

variable {I : Type*} [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

theorem isClosed_psdContraction : IsClosed {A : Mat I | isPSDContraction A} := by
  let S := ⋂ x : Vec I, ⋂ y : Vec I, {A : Mat I | ⟪toOperator A x,y⟫ = ⟪x,toOperator A y⟫}
  let T := ⋂ x : Vec I, {A : Mat I | 0 ≤ ⟪x,toOperator A x⟫} ∩
    {A : Mat I | ⟪x,toOperator A x⟫ ≤ ‖x‖^2}
  have hS : IsClosed S := by
    unfold S
    apply isClosed_iInter fun x => isClosed_iInter fun y => ?_
    apply isClosed_eq
    · exact (linearTest y x).continuous.congr (fun A => (show ⟪y,toOperator A x⟫ = ⟪toOperator A x,y⟫ from real_inner_comm (toOperator A x) y))
    · exact (linearTest x y).continuous
  have hT : IsClosed T := by
    unfold T
    apply isClosed_iInter fun x => ?_
    exact (isClosed_le continuous_const (linearTest x x).continuous).inter
      (isClosed_le (linearTest x x).continuous continuous_const)
  have hEq : {A : Mat I | isPSDContraction A} = S ∩ T := by
    ext A
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,S,T,isPSDContraction,LinearMap.IsSymmetric,
      ContinuousLinearMap.coe_coe]
  rw [hEq]
  exact hS.inter hT

theorem uniform_ridge_bounds {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∃ H K : ℝ,
      (∀ A : Mat I, isPSDContraction A → ‖A‖ ≤ C → |ridgeEntropy η A| ≤ H) ∧
      (∀ A : Mat I, isPSDContraction A → ‖A‖ ≤ C → ‖toCoordinates (ridgeTangent η A)‖ ≤ K) := by
  let S := Metric.closedBall (0 : Mat I) C ∩ {A : Mat I | isPSDContraction A}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right isClosed_psdContraction
  have hI : ContinuousOn (ridgeEntropy (I := I) η) S :=
    fun A hA => (ridgeEntropy_continuousAt hη A hA.2.1 (fun x => (hA.2.2 x).1)).continuousWithinAt
  have hK : ContinuousOn (fun A : Mat I => toCoordinates (ridgeTangent η A)) S := by
    intro A hA
    exact (toCoordinates (I := I)).continuous.continuousAt.comp_continuousWithinAt
      ((ridgeTangent_continuousAt hη A hA.2.1 (fun x => (hA.2.2 x).1)).continuousWithinAt)
  obtain ⟨H,hH⟩ := hS.exists_bound_of_continuousOn hI
  obtain ⟨K,hK'⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨H,K,?_,?_⟩
  · intro A hPA hBA
    have hx : A ∈ S := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hBA,hPA⟩
    simpa only [Real.norm_eq_abs] using hH A hx
  · intro A hPA hBA
    have hx : A ∈ S := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hBA,hPA⟩
    exact hK' A hx

end
end ColdStartV13.VisitMatrixBounds
