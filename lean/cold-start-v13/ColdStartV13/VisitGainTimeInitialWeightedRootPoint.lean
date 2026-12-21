import ColdStartV13.VisitGainTimeInitialAugmentedPrice

/-! At the same frozen physical root, the normalized side momentum
(r_β z_β) is charged by the written curvature plus the native
initial-Hessian bank. The factor is left literal for the subsequent
one-observation transport; no averaging or law replacement occurs. -/
namespace ColdStartV13.VisitGainTimeInitialWeightedRootPoint
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNPos)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitGainTimeInitialSideHeat (potential)
open ColdStartV13.VisitGainTimeInitialSideMultiplier (multiplier)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X, (∀ x z,D x z=B C.frame t x z) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ (w x z : X) (r : ℝ),
        let J := potential C t w
        let hJ := (VisitGainTimeInitialSideHeat.actual C ht w).1
        let N := multiplier D s w
        ‖hNRoot J hJ N x (r • z)‖^2 ≤
          r^2*(⟪z,VisitGainTimeInitialHessian.matrix C t (x+t • w) z⟫_ℝ+
          (12*priceC C.q)^2*C.a*initialGram C.frame (prior C) (x,(D x).symm w) z z) := by
  obtain ⟨D,hD,hBudget⟩ := VisitGainTimeInitialAugmentedPrice.actual C ht
  obtain ⟨E,hE,_,_,hSmooth⟩ := VisitGainTimeInitialSideMultiplier.actual C ht
  have he : E=D := funext fun x=>Equiv.ext fun z=>(hE x z).trans (hD x z).symm
  refine ⟨D,hD,?_⟩
  intro s hs w x z r J hJ N
  have hN : ContDiff ℝ 2 N := by
    change ContDiff ℝ 2 (multiplier D s w)
    rw [←he]
    exact (hSmooth s hs w).1
  have hND : DifferentiableAt ℝ N x := hN.differentiable (by norm_num) _
  have hPSD (y v : X) : 0≤fderiv ℝ (fderiv ℝ J) y v v :=
    (VisitGainTimeInitialSideHeat.curvature C ht w y v).1
  have hH := hessianRoot_inner J hJ hPSD x z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hH
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    VisitGainTimeAugmentedDerivative.square J hJ hPSD N x z hND,hH,
    ←VisitGainTimeAugmentedDerivative.form J N x z hND]
  exact mul_le_mul_of_nonneg_left ((hBudget s hs w).2 x z) (sq_nonneg r)

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialWeightedRootPoint

