import ColdStartV13.VisitGeneralSelectedSmooth
import ColdStartV13.VisitAdjointSourceClockMeasurable
namespace ColdStartV13.VisitGeneralSelectedMeasurable

open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker (momentumSlot)
open ColdStartV13.VisitGeneralSelectedSmooth ColdStartV13.VisitGeneralSelectedField
open ColdStartV13.VisitAdjointMomentumJet (first_jet_formula slot₁)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_subprobability)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.OUGradientBudget (observedPair)
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "D1" => (S →L[ℝ] X)
local notation "D2" => (S →L[ℝ] D1)
local notation "Op" => (X →L[ℝ] X)

theorem source_clock_joint_measurable (w : ℝ → S → X) (a : ℝ) (t : ℝ→ℝ) (ht : Measurable t) (χ : ℝ → ℝ)
    (hχ : ∀ p, χ p ≤ 1) (hW : ∀ p, ContDiff ℝ 2 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hDer : ∀ o x, fderiv ℝ (selectedBlock w t a χ o) x =
      ∫ q, fderiv ℝ (fun y => retainedBlock w t o y q) x ∂(bumpLaw a χ).prod Γ) :
    StronglyMeasurable (fun y : S => selectedBlock w t a χ y.2 y.1) ∧
    StronglyMeasurable (fun y : S => fderiv ℝ (selectedBlock w t a χ y.2) y.1) := by
  let T := fun q : S × (ℝ × X) => (q.2.1,(q.1.1,clockRead t q.2.1 q.1.2 q.2.2))
  have hT : Measurable T := by
    unfold T clockRead observedPair ColdStartV13.OUIntegratedMark.clock
    fun_prop
  let B := fun q : S × (ℝ × X) => retainedBlock w t q.1.2 q.1.1 q.2
  let D := fun q : S × (ℝ × X) =>
    fderiv ℝ (fun y => retainedBlock w t q.1.2 y q.2) q.1.1
  have hB : StronglyMeasurable B :=
    momentumSlot.continuous.comp_stronglyMeasurable (hD1.comp_measurable hT)
  let L : D2 → (X →L[ℝ] Op) := fun F => momentumSlot.comp (F.comp (inl ℝ X X))
  have hL : Continuous L := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hD : StronglyMeasurable D := by
    have he : D = fun q => L (fderiv ℝ (fderiv ℝ (w (T q).1)) (T q).2) := by
      funext q
      have he : (fun y=>retainedBlock w t q.1.2 y q.2) =
          ColdStartV13.VisitAdjointMomentumJet.momentumBlock (w q.2.1) (T q).2.2 := by
        funext y
        ext z
        rfl
      unfold D
      rw [he,first_jet_formula _ _ _ (hW q.2.1)]
      rfl
    rw [he]
    exact hL.comp_stronglyMeasurable (hD2.comp_measurable hT)
  let μ := (bumpLaw a χ).prod Γ
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ).1
  have hBB : StronglyMeasurable (fun y : S => ∫ q, B (y,q) ∂μ) := hB.integral_prod_right
  have hDD : StronglyMeasurable (fun y : S => ∫ q, D (y,q) ∂μ) := hD.integral_prod_right
  refine ⟨hBB, ?_⟩
  have he : (fun y : S => fderiv ℝ (selectedBlock w t a χ y.2) y.1) =
      fun y => ∫ q, D (y,q) ∂μ := by
    funext y
    exact hDer y.2 y.1
  rwa [he]

end
end ColdStartV13.VisitGeneralSelectedMeasurable

#print axioms ColdStartV13.VisitGeneralSelectedMeasurable.source_clock_joint_measurable
