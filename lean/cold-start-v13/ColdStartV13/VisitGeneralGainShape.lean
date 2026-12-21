import ColdStartV13.VisitGeneralGainMatrix
namespace ColdStartV13.VisitGeneralGainShape
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix
open ColdStartV13.VisitGeneralGainObservation ColdStartV13.VisitGainFamilyObservation ColdStartV13.VisitGainFamilyPotential
open ColdStartV13.VisitPhysicalMomentumLower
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

def operator (μ : Measure (V I)) (χ g : ℝ→ℝ) (a v : ℝ) (x : V I) : V I→L[ℝ]V I :=
  toOperator (average μ χ g a v x)
omit [DecidableEq I] in
theorem operator_measurable [MeasurableSpace ((V I)→L[ℝ]V I)] [BorelSpace ((V I)→L[ℝ]V I)]
    (μ : Measure (V I)) [IsFiniteMeasure μ] {χ g : ℝ→ℝ} (hχ : Measurable χ) (hg : Measurable g) (a v : ℝ) :
    Measurable (operator μ χ g a v) := toOperator.continuous.measurable.comp (average_measurable μ hχ hg)

theorem shape (μ : Measure (V I)) [IsProbabilityMeasure μ] (χ : ℝ→ℝ) (hB : ∀p,0≤χ p ∧ χ p≤1)
    {g dg : ℝ→ℝ} {a v m η : ℝ} (C : Chart g dg a v m η) (x : V I) :
    (operator μ χ g a v x).IsSymmetric ∧ ∀y : V I, -(v/η)*‖y‖^2≤⟪y,operator μ χ g a v x y⟫ := by
  let u := a+1
  have hu : a≤u := by dsimp [u]; linarith
  have huv : u<v := C.gap
  have hLen : u-a≤1 := by dsimp [u]; linarith
  have hη := C.positiveNoise
  let ρ := (volume : Measure ℝ).restrict (Icc a u)
  let Γ := stdGaussian (V I)
  let m := ρ.prod Γ
  let K := fun w : ℝ×V I => kernel μ χ g v (w.1,(x,w.2))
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
      K w = χ w.1 • qCoordinates (gainPotential μ (g w.1))
        (observer g v (w.1,(x,w.2))) := by
    unfold K kernel
    rw [matrix_eq μ (C.bounds (show w.1∈Icc a v from ⟨hw.1,hw.2.trans huv.le⟩)).1]
  have hh (y z : V I) : ⟪y,operator μ χ g a v x z⟫ =
      qTest y z (∫ w, K w ∂m) := rfl
  constructor
  · intro y z
    change ⟪operator μ χ g a v x y,z⟫ = ⟪y,operator μ χ g a v x z⟫
    rw [real_inner_comm z,hh z y,hh y z]
    have hz : ∀ᵐ w ∂m, (qTest z y-qTest y z) (K w) = 0 := by
      filter_upwards [hP] with w hw
      rw [hf w hw,map_smul,smul_eq_mul]
      let A := qCoordinates (gainPotential μ (g w.1)) (observer g v (w.1,(x,w.2)))
      change χ w.1*(qTest z y A-qTest y z A) = 0
      rw [qTest_apply,qTest_apply]
      have hS := q_operator_symmetric (gainPotential μ (g w.1))
        (gainPotential_contDiff μ (C.bounds (show w.1∈Icc a v from ⟨hw.1,hw.2.trans huv.le⟩)).1)
        (observer g v (w.1,(x,w.2))) y z
      have hInner : ⟪z,toOperator A y⟫ = ⟪y,toOperator A z⟫ :=
        (real_inner_comm (toOperator A y) z).trans hS
      rw [hInner,sub_self,mul_zero]
    exact sub_eq_zero.mp (conditional_linear_zero m K (qTest z y-qTest y z) hz)
  · intro y
    have hV : 0 ≤ v := by linarith [C.start,C.gap]
    rw [hh y y]
    have hBound : ∀ᵐ w ∂m, -(v/η*‖y‖^2) ≤ qTest y y (K w) := by
      filter_upwards [hP] with w hw
      have ⟨hn,hi,hvη⟩ := C.bounds (show w.1∈Icc a v from ⟨hw.1,hw.2.trans huv.le⟩)
      rw [hf w hw,map_smul,smul_eq_mul,qTest_apply,VisitMomentumRegression.q_uses_actual_hessian _ (gainPotential_contDiff μ hn)]
      have hlo := gainPotential_relative_lower μ hn (M:=v/η) (by linarith) (observer g v (w.1,(x,w.2))) y
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (hB w.1).1)
      have hcoef : 0≤v/η*‖y‖^2 := by positivity
      have hle := mul_le_of_le_one_left hcoef (hB w.1).2
      linarith
    simpa only [neg_mul] using conditional_linear_lower m K (qTest y y)
      (show 0 ≤ v/η*‖y‖^2 by positivity) hMass hBound
end
end ColdStartV13.VisitGeneralGainShape
#print axioms ColdStartV13.VisitGeneralGainShape.shape
