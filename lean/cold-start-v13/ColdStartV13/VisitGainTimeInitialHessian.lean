import ColdStartV13.VisitTranslatedReferenceHessian
import ColdStartV13.VisitMeanForcePhysicalHessian
import ColdStartV13.VisitMeanForcePressureGeometry

/-! Continuous initial-time Hessian from the very heat reference of
the reduced time pair-column, with exact PSD and a upper bounds.
The auxiliary radius is sqrt(1-t²), not a sampled length. -/
namespace ColdStartV13.VisitGainTimeInitialHessian
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitMeanForcePhysicalHessian (gradient_clm)
open ColdStartV13.VisitStackAmbientCurvature
open ColdStartV13.HeatFlowVelocity ColdStartV13.FisherHeatPointwise
open ColdStartV13.GaussianConvolution
open ColdStartV13.VisitTranslatedReferenceHessian (hess)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def matrix (C : Data d) (t : ℝ) (x : X) : X→L[ℝ]X :=
  fderiv ℝ (gradient (heatPotential (prior C) (1-t^2))) x

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) :
    let H := matrix C t x
    H.IsSymmetric ∧
      (∀u v,inner ℝ u (H v)=hess (prior C) (1-t^2) x u v) ∧
      (∀v,0 ≤ inner ℝ v (H v) ∧ inner ℝ v (H v) ≤ C.a*‖v‖^2) := by
  intro H
  let δ := 1-t^2
  let r := Real.sqrt δ
  have hδ : 0<δ := by
    dsimp only [δ]
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hr : 0<r := Real.sqrt_pos.2 hδ
  have hr₁ : r≤1 := Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg t))
  let V := heatPotential (prior C) δ
  have hv : V=smoothedPotential (prior C) r := heatPotential_eq_smoothed _ hδ
  have hc : ContDiff ℝ 2 V := by
    rw [hv]
    exact smoothedPotential_contDiff (prior C) hr
  have hG := gradient_clm V hc x
  change H.IsSymmetric ∧ _ at hG
  refine ⟨hG.1,?_,?_⟩
  · intro u v
    have hEq : inner ℝ u (H v)=fderiv ℝ (fderiv ℝ V) x u v :=
      ((hG.1 u v).symm).trans (hG.2 u v)
    refine hEq.trans ?_
    have hD : fderiv ℝ V=-(fderiv ℝ (logDensity (prior C) δ)) := by
      funext y
      change fderiv ℝ (-(logDensity (prior C) δ)) y=_
      exact fderiv_neg
    change fderiv ℝ (fderiv ℝ V) x u v= -fderiv ℝ (fderiv ℝ (logDensity (prior C) δ)) x u v
    simp only [hD,fderiv_neg,neg_apply]
  · intro v
    let P : Point d := ⟨r,x,hr,hr₁⟩
    have hp := point_energy C.hk C.pars.1 C.hsc (C.hU.differentiable one_ne_zero)
      C.hlip C.x₀ C.hmode P v
    have hP : inner ℝ v (H v)=energy C.U C.a P v := by
      calc
        _ = inner ℝ (H v) v := real_inner_comm _ _
        _ = fderiv ℝ (fderiv ℝ V) x v v := hG.2 v v
        _ = _ := by
          change fderiv ℝ (fderiv ℝ V) x v v=
            fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) r)) x v v
          rw [hv]
    rw [hP]
    exact hp

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialHessian
