import ColdStartV13.VisitPhysicalMomentumMatrix
import ColdStartV13.VisitClockLinearForms
import ColdStartV13.VisitMatrixCoordinates
import ColdStartV13.VisitRidgeMomentumTest

/-! The actual precision-averaged momentum matrix is symmetric and
has its conditional lower spectral bound on every upper-row fibre. -/
namespace ColdStartV13.VisitPhysicalMomentumLower
open MeasureTheory ProbabilityTheory InnerProductSpace Finset Set Real Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockLinearForms
open ColdStartV13.VisitRidgeMomentumTest (coord_adjoint_entry)
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def qTest (x y : V I) : Mat I →L[ℝ] ℝ :=
  (innerSL ℝ x).comp ((ContinuousLinearMap.apply ℝ (V I) y).comp toOperator)

omit [DecidableEq I] in
theorem qTest_apply (x y : V I) (A : Mat I) : qTest x y A = ⟪x,toOperator A y⟫ := rfl

theorem q_operator_symmetric (W : V I → ℝ) (hW : ContDiff ℝ 2 W) (x : V I) :
    (toOperator (qCoordinates W x)).IsSymmetric := by
  let A := toOperator (qCoordinates W x)
  have hE : toCoordinates A.adjoint = toCoordinates A := by
    ext α
    rcases α with ⟨i,j⟩
    rw [coord_adjoint_entry]
    change toCoordinates (toOperator (qCoordinates W x)) (j,i) = _
    rw [toCoordinates_toOperator]
    exact qEntry_symmetric W hW j i x
  have hAdj : A.adjoint = A := by
    have h := congrArg toOperator hE
    simpa only [toOperator_toCoordinates] using h
  intro y z
  change ⟪A y,z⟫ = ⟪y,A z⟫
  simpa only [hAdj] using A.adjoint_inner_left z y

def physicalClockOperator (μ : Measure (V I)) (χ : ℝ → ℝ) (c a u v : ℝ) (x : V I) :
    V I →L[ℝ] V I :=
  toOperator (physicalClockT μ χ c a u v x)

omit [DecidableEq I] in
theorem physicalClockOperator_measurable [MeasurableSpace (V I →L[ℝ] V I)]
    [BorelSpace (V I →L[ℝ] V I)] (μ : Measure (V I)) [IsFiniteMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (c a u v : ℝ) :
    Measurable (physicalClockOperator μ χ c a u v) :=
  toOperator.continuous.measurable.comp (physicalClockT_measurable μ hχ c a u v)

theorem physicalClockOperator_shape (μ : Measure (V I)) [IsProbabilityMeasure μ]
    (χ : ℝ → ℝ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1) (x : V I) :
    (physicalClockOperator μ χ c a u v x).IsSymmetric ∧
      ∀ y : V I, -(2*v)*‖y‖^2 ≤ ⟪y,physicalClockOperator μ χ c a u v x y⟫ := by
  let ρ := (volume : Measure ℝ).restrict (Icc a u)
  let Γ := stdGaussian (V I)
  let m := ρ.prod Γ
  let K := fun w : ℝ×V I => physicalClockMatrixKernel μ χ c v (w.1,(x,w.2))
  have : IsProbabilityMeasure Γ := by unfold Γ; infer_instance
  have hMass : m.real univ ≤ 1 := by
    unfold m
    rw [Measure.real_def,←univ_prod_univ,Measure.prod_prod,show Γ univ = 1 from measure_univ,mul_one,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
    exact hLen
  have hP : ∀ᵐ w : ℝ×V I ∂m, w.1 ∈ Icc a u :=
    (measurePreserving_fst (μ:=ρ) (ν:=Γ)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  have hf (w : ℝ×V I) (hw : w.1 ∈ Icc a u) :
      K w = χ w.1 • qCoordinates (physicalMomentumPotential μ c w.1)
        (physicalMatrixObserver c v (w.1,(x,w.2))) := by
    unfold K physicalClockMatrixKernel
    rw [fibreQ_is_actual μ hc₀ hc₁ (ha.trans hw.1)]
  have hh (y z : V I) : ⟪y,physicalClockOperator μ χ c a u v x z⟫ =
      qTest y z (∫ w, K w ∂m) := rfl
  constructor
  · intro y z
    change ⟪physicalClockOperator μ χ c a u v x y,z⟫ = ⟪y,physicalClockOperator μ χ c a u v x z⟫
    rw [real_inner_comm z,hh z y,hh y z]
    have hz : ∀ᵐ w ∂m, (qTest z y-qTest y z) (K w) = 0 := by
      filter_upwards [hP] with w hw
      rw [hf w hw,map_smul,smul_eq_mul]
      let A := qCoordinates (physicalMomentumPotential μ c w.1) (physicalMatrixObserver c v (w.1,(x,w.2)))
      change χ w.1*(qTest z y A-qTest y z A) = 0
      rw [qTest_apply,qTest_apply]
      have hS := q_operator_symmetric (physicalMomentumPotential μ c w.1)
        (physical_momentum_contDiff μ hc₀ hc₁ (ha.trans hw.1))
        (physicalMatrixObserver c v (w.1,(x,w.2))) y z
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
      have hlo := physical_momentum_Q_lower μ hc₀ hc₁ hp
        (physicalMatrixObserver c v (w.1,(x,w.2))) y
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (hB w.1).1)
      have h := mul_le_mul_of_nonneg_right hvp (by positivity : 0 ≤ 2*‖y‖^2)
      have hP0 : 0 ≤ w.1 := by linarith
      have hh' := mul_le_of_le_one_left (show 0 ≤ 2*w.1*‖y‖^2 by positivity) (hB w.1).2
      nlinarith
    simpa only [neg_mul] using conditional_linear_lower m K (qTest y y)
      (show 0 ≤ 2*v*‖y‖^2 by positivity) hMass hBound

end
end ColdStartV13.VisitPhysicalMomentumLower
