import ColdStartV13.VisitGainTimeInitialWeightedSide
import ColdStartV13.VisitGainTimeAugmentedDerivative
import ColdStartV13.VisitGainTimeInitialSideHeat

/-! Original conditional form H_N ≤ H_* (at the actual retained heat
center) plus the dimension-free multiplier derivative charge. Both
terms use exactly the same fitted root inverse. -/
namespace ColdStartV13.VisitGainTimeInitialAugmentedPrice
open Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackPureGlobalFirst (init_nonneg)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGainTimeInitialSideMultiplier (multiplier)
open ColdStartV13.VisitGainTimeInitialSideHeat (potential)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X, (∀ x z,D x z=B C.frame t x z) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ w : X,
        let N := multiplier D s w
        let J := potential C t w
        (∀ x,‖N x‖≤1) ∧
        ∀ x v, ⟪v,hNPos J N x v⟫_ℝ ≤
          ⟪v,VisitGainTimeInitialHessian.matrix C t (x+t • w) v⟫_ℝ+
          (12*priceC C.q)^2*C.a*initialGram C.frame (prior C) (x,(D x).symm w) v v := by
  obtain ⟨D,hD,hS,hI,hN⟩ := VisitGainTimeInitialSideMultiplier.actual C ht
  refine ⟨D,hD,?_⟩
  intro s hs w N J
  obtain ⟨hSmooth,_,hContract,_⟩ := hN s hs w
  refine ⟨hContract,?_⟩
  intro x v
  have hDiff : DifferentiableAt ℝ N x := hSmooth.differentiable (by norm_num) _
  rw [VisitGainTimeAugmentedDerivative.form J N x v hDiff,
    VisitGainTimeInitialSideHeat.matrix C ht w x v v]
  refine add_le_add (le_refl _) ?_
  let H := initialGram C.frame (prior C) (x,(D x).symm w) v v
  have hP := VisitGainTimeInitialWeightedSide.derivative C ht D hD hS hI hs.1 x w v
    (std (I:=Fin d))
  have hH : 0≤H := init_nonneg C.hk C.pars.1 (C.hU.differentiable one_ne_zero)
    C.hsc C.hlip C.x₀ C.hmode C.frame _ _
  have hn : 0≤s*(1/16-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hScale : 256*s^2≤1 := by nlinarith only [hs.2,hn]
  exact hP.trans (by
    change 256*s^2*(12*priceC C.q)^2*C.a*H≤(12*priceC C.q)^2*C.a*H
    calc
      _ = (256*s^2)*((12*priceC C.q)^2*C.a*H) := by ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (sq_nonneg _) C.pars.1.le) hH) hScale)

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialAugmentedPrice
