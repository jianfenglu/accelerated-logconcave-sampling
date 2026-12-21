import ColdStartV13.VisitInterpolatedMomentumMatrix
import ColdStartV13.VisitPhysicalMomentumLower

/-! Spectral lower form and symmetry for the actual average of the
scaled interpolated row. -/
namespace ColdStartV13.VisitInterpolatedMomentumLower

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Set Real Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInterpolatedMomentumMatrix ColdStartV13.VisitPhysicalMomentumMatrix
open ColdStartV13.VisitInterpolatedMomentumPrice ColdStartV13.VisitInterpolatedMomentumPotential
open ColdStartV13.VisitPhysicalMomentumLower ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockLinearForms
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def interpolatedClockOperator (μ : Measure (V I)) (χ : ℝ → ℝ) (κ h a u v : ℝ) (x : V I) :
    V I →L[ℝ] V I :=
  toOperator (interpolatedClockT μ χ κ h a u v x)

omit [DecidableEq I] in
theorem interpolatedClockOperator_measurable [MeasurableSpace (V I →L[ℝ] V I)]
    [BorelSpace (V I →L[ℝ] V I)] (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (κ h a u v : ℝ) :
    Measurable (interpolatedClockOperator μ χ κ h a u v) :=
  toOperator.continuous.measurable.comp (interpolatedClockT_measurable μ hχ κ h a u v)

theorem interpolatedClockOperator_shape (μ : Measure (V I)) [IsProbabilityMeasure μ]
    (χ : ℝ → ℝ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {κ h a u v : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 128/127)
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1/10) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1) (hWin : h*(v+2) ≤ 3/2) (x : V I) :
    (interpolatedClockOperator μ χ κ h a u v x).IsSymmetric ∧
      ∀ y : V I, -(2*v)*‖y‖^2 ≤ ⟪y,interpolatedClockOperator μ χ κ h a u v x y⟫ := by
  let ρ := (volume : Measure ℝ).restrict (Icc a u)
  let Γ := stdGaussian (V I)
  let m := ρ.prod Γ
  let K := fun w : ℝ×V I => interpolatedClockKernel μ χ κ h v (w.1,(x,w.2))
  have : IsProbabilityMeasure Γ := by unfold Γ; infer_instance
  have hMass : m.real univ ≤ 1 := by
    unfold m
    rw [Measure.real_def,←univ_prod_univ,Measure.prod_prod,show Γ univ = 1 from measure_univ,mul_one,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
    exact hLen
  have hP : ∀ᵐ w : ℝ×V I ∂m, w.1 ∈ Icc a u :=
    (measurePreserving_fst (μ:=ρ) (ν:=Γ)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  have hWinP (p : ℝ) (hp : p ∈ Icc a u) : h*(p+2) ≤ 3/2 :=
    (mul_le_mul_of_nonneg_left (by linarith [hp.2.trans huv.le]) hh₀).trans hWin
  have hCurv (p : ℝ) (hp : p ∈ Icc a u) :=
    interpolated_momentum_curvature μ hκ hκ₁ hh₀ hh₁ (ha.trans hp.1) (hWinP p hp)
  have hf (w : ℝ×V I) (hw : w.1 ∈ Icc a u) :
      K w = χ w.1 • qCoordinates (interpolatedPotential μ κ h w.1)
        (physicalMatrixObserver 0 v (w.1,(x,w.2))) := by
    unfold K interpolatedClockKernel
    rw [interpolated_fibreQ_actual μ hκ hκ₁ hh₀ hh₁ (ha.trans hw.1) (hWinP w.1 hw)]
  have hh (y z : V I) : ⟪y,interpolatedClockOperator μ χ κ h a u v x z⟫ =
      qTest y z (∫ w, K w ∂m) := rfl
  constructor
  · intro y z
    change ⟪interpolatedClockOperator μ χ κ h a u v x y,z⟫ = ⟪y,interpolatedClockOperator μ χ κ h a u v x z⟫
    rw [real_inner_comm z,hh z y,hh y z]
    have hz : ∀ᵐ w ∂m, (qTest z y-qTest y z) (K w) = 0 := by
      filter_upwards [hP] with w hw
      rw [hf w hw,map_smul,smul_eq_mul]
      let A := qCoordinates (interpolatedPotential μ κ h w.1) (physicalMatrixObserver 0 v (w.1,(x,w.2)))
      change χ w.1*(qTest z y A-qTest y z A) = 0
      rw [qTest_apply,qTest_apply]
      have hS := q_operator_symmetric (interpolatedPotential μ κ h w.1)
        (hCurv w.1 hw).1
        (physicalMatrixObserver 0 v (w.1,(x,w.2))) y z
      have hInner : ⟪z,toOperator A y⟫ = ⟪y,toOperator A z⟫ :=
        (real_inner_comm (toOperator A y) z).trans hS
      rw [hInner,sub_self,mul_zero]
    exact sub_eq_zero.mp (conditional_linear_zero m K (qTest z y-qTest y z) hz)
  · intro y
    have hV : 0 ≤ v := by linarith
    rw [hh y y]
    have hBound : ∀ᵐ w ∂m, -(2*v*‖y‖^2) ≤ qTest y y (K w) := by
      filter_upwards [hP] with w hw
      have hp := ha.trans hw.1
      have hvp := hw.2.trans huv.le
      rw [hf w hw,map_smul,smul_eq_mul,qTest_apply]
      have hlo : -(2*w.1)*‖y‖^2 ≤ ⟪y,toOperator
          (qCoordinates (interpolatedPotential μ κ h w.1) (physicalMatrixObserver 0 v (w.1,(x,w.2)))) y⟫ := by
        rw [q_uses_actual_hessian _ (hCurv w.1 hw).1]
        exact (hCurv w.1 hw).2.2.2 _ y
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (hB w.1).1)
      have h := mul_le_mul_of_nonneg_right hvp (by positivity : 0 ≤ 2*‖y‖^2)
      have hP0 : 0 ≤ w.1 := by linarith
      have hh' := mul_le_of_le_one_left (show 0 ≤ 2*w.1*‖y‖^2 by positivity) (hB w.1).2
      nlinarith
    simpa only [neg_mul] using conditional_linear_lower m K (qTest y y)
      (show 0 ≤ 2*v*‖y‖^2 by positivity) hMass hBound

end
end ColdStartV13.VisitInterpolatedMomentumLower

open ColdStartV13.VisitInterpolatedMomentumLower
#print axioms interpolatedClockOperator_shape
