import ColdStartV13.VisitActualAdjointRawClockInputs
import ColdStartV13.VisitActualClockWindowSupport

namespace ColdStartV13.VisitActualWindowClockTransfer
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitPositionClockMarker (selectedBlock)
open ColdStartV13.VisitActualClockWindowSupport
open ColdStartV13.VisitActualAdjointRawClockInputs (primitive_score_produces_actual_clock_inputs)
open scoped ContDiff
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

theorem primitive_window_scores_actual_clock_smoothness
    [DecidableEq I] (w : ℝ → S → X)
    {c a v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχm : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hW : ∀ p ∈ Icc a (a+1), ContDiff ℝ 3 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2))
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ p ∈ Icc a (a+1), ∀ y : S,
      ‖fderiv ℝ (w p) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) y‖ ≤ C*(1+‖y‖)^n) :
    ∀ o, ContDiff ℝ 2 (selectedBlock w c a v χ o) := by
  let w' := fun p => w (clipPrecision a p)
  have he : selectedBlock w' c a v χ = selectedBlock w c a v χ := selectedBlock_clip w c a v χ
  rw [← he]
  let F : ℝ × S → ℝ × S := fun q => (clipPrecision a q.1,q.2)
  have hF : Measurable F :=
    ((clipPrecision_measurable a).comp measurable_fst).prodMk measurable_snd
  exact (primitive_score_produces_actual_clock_inputs w' hc₀ hc₁ ha hv χ hχm hχ₀ hχ₁
    (fun p => hW (clipPrecision a p) (clipPrecision_mem a p))
    (hD1.comp_measurable hF) (hD2.comp_measurable hF) (hD3.comp_measurable hF) n hC
    (fun p _ y => hGrow (clipPrecision a p) (clipPrecision_mem a p) y)).1

/-- Transfer any property of the actual selected clock (including the
joint adjoint with its position derivatives) from an all-real extension
of the score. All extension data are constructed from window hypotheses. -/
theorem selected_clock_property_from_window_score
    [DecidableEq I] (w : ℝ → S → X) (c a v : ℝ) (χ : ℝ → ℝ)
    (P : (X → X → (X →L[ℝ] X)) → Prop)
    (hW : ∀ p ∈ Icc a (a+1), ContDiff ℝ 3 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2))
    (hApply : ∀ w' : ℝ → S → X,
      (∀ p ∈ Icc a (a+1), w' p = w p) →
      (∀ p, ContDiff ℝ 3 (w' p)) →
      StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w' q.1) q.2) →
      StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w' q.1)) q.2) →
      StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w' q.1))) q.2) →
      P (selectedBlock w' c a v χ)) :
    P (selectedBlock w c a v χ) := by
  let w' := fun p => w (clipPrecision a p)
  have he : selectedBlock w' c a v χ = selectedBlock w c a v χ := selectedBlock_clip w c a v χ
  let F : ℝ × S → ℝ × S := fun q => (clipPrecision a q.1,q.2)
  have hF : Measurable F :=
    ((clipPrecision_measurable a).comp measurable_fst).prodMk measurable_snd
  rw [← he]
  exact hApply w' (fun p hp => congrArg w (clipPrecision_eq hp))
    (fun p => hW (clipPrecision a p) (clipPrecision_mem a p))
    (hD1.comp_measurable hF) (hD2.comp_measurable hF) (hD3.comp_measurable hF)

end
end ColdStartV13.VisitActualWindowClockTransfer


