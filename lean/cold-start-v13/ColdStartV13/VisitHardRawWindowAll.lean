import ColdStartV13.VisitHardRawClockAll
import ColdStartV13.VisitActualClockWindowSupport
namespace ColdStartV13.VisitActualWindowPositionAdjoint

open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker (selectedBlock)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported)
open ColdStartV13.VisitActualJointAdjointFromClock (actual_joint_adjoint_from_clock)
open ColdStartV13.VisitActualAdjointRawClockInputs (primitive_score_produces_actual_clock_inputs)
open ColdStartV13.VisitAdjointRootGrowth (root_form_growth augmented_root_polynomial)
open ColdStartV13.VisitActualClockWindowSupport (clipPrecision clipPrecision_mem clipPrecision_eq clipPrecision_measurable selectedBlock_clip)
open scoped ContDiff Gradient ENNReal RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

/-- Exact Appendix B position-adjoint energy inequality. All clock
smoothness, envelope, field growth, canonical root budgets and moment
premises are derived from the unaveraged score and raw coefficient jets.
The ensuing spectral score-multiplier estimate is a separate step. -/
theorem actual_position_adjoint_from_window_jets_all {W : X → ℝ}
    (hW : ContDiff ℝ 2 W) (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) vol)
    (ℓ : X → X → ℝ) (hℓ : ∀ o, ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o, Integrable (fun x => exp (-(W x-ℓ o x))) vol)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) {c a v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχm : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hL : ∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (L p))
    (q : S → ℝ≥0∞) (hq : Measurable q)
    (A : X → ℝ) (hA : ∀ o, 0 < A o)
    (hDen : ∀ x o, q (x,o) = ENNReal.ofReal (A o * exp (-(W x-ℓ o x))))
    {b C₀ : ℝ} (hb : 0 < b) (hC₀ : 0 ≤ C₀)
    (hGaussian : ∀ᵐ z ∂Measure.prod vol vol, q z ≤ ENNReal.ofReal (C₀ * exp (-b*‖z‖^2)))
    [IsFiniteMeasure ((Measure.prod vol vol).withDensity q)]
    (n : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ C*(1+‖x‖)^n)
    (hN₁ : ∀ x, ‖fderiv ℝ N x‖ ≤ C*(1+‖x‖)^n)
    (hU : StronglyMeasurable (fun z : S => gradient (ℓ z.2) z.1))
    (hUG : ∀ z : S, ‖gradient (ℓ z.2) z.1‖ ≤ C*(1+‖z‖)^n) :
    let w := fun p => momScore (L p)
    let μ := (Measure.prod vol vol).withDensity q
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let M := hNRoot W hW N
    let B := fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1 +
      scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let Δ := fun z : S => ‖localDiv e (gradient W) (sourceR N (T z.2)) z.1‖^2
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 3 (w p)) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ y : S,
      ‖fderiv ℝ (w p) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) y‖ ≤ C*(1+‖y‖)^n) →
    Measurable (fun z : S => localDiv e (gradient W) (sourceR N (T z.2)) z.1) ∧
    Integrable (fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1) μ ∧
    Integrable Δ μ ∧ (∫ z, Δ z ∂μ) ≤ 100*(∫ z, B z ∂μ) := by
  intro w μ e T M B Δ hWscore hD1 hD2 hD3 hRaw
  let clip := clipPrecision a
  let L' := fun p => L (clip p)
  have hL' p : ContDiff ℝ 2 (L' p) := hL (clip p) (clipPrecision_mem a p)
  let C' : ℝ × S → ℝ × S := fun q => (clip q.1,q.2)
  have hC' : Measurable C' :=
    ((clipPrecision_measurable a).comp measurable_fst).prodMk measurable_snd
  let w' := fun p => momScore (L' p)
  have hT' : selectedBlock w' c a v χ = selectedBlock w c a v χ := selectedBlock_clip w c a v χ
  let P (TT : X → X → X →L[ℝ] X) : Prop :=
    let B' := fun z : S => hsSq e ((M z.1).comp (TT z.2 z.1)) + jetCost e (TT z.2) z.1 +
      scoreCost (gradient (ℓ z.2)) (TT z.2) z.1
    let Δ' := fun z : S => ‖localDiv e (gradient W) (sourceR N (TT z.2)) z.1‖^2
    Measurable (fun z : S => localDiv e (gradient W) (sourceR N (TT z.2)) z.1) ∧
    Integrable (fun z : S => hsSq e ((M z.1).comp (TT z.2 z.1)) + jetCost e (TT z.2) z.1) μ ∧
    Integrable Δ' μ ∧ (∫ z, Δ' z ∂μ) ≤ 100*(∫ z, B' z ∂μ)
  change P (selectedBlock w c a v χ)
  apply (congrArg P hT').mp
  have hF := ColdStartV13.VisitActualRawPositionAdjoint.actual_position_adjoint_from_primitive_jets_all
    hW hPSD hZ ℓ hℓ hJoint N hN hNop L' hc₀ hc₁ ha hv χ hχm hχ₀ hχ₁ hL'
    q hq A hA hDen hb hC₀ hGaussian n hC hH hN₁ hU hUG
    (fun p => hWscore (clip p) (clipPrecision_mem a p)) (hD1.comp_measurable hC') (hD2.comp_measurable hC')
    (hD3.comp_measurable hC') (fun p _ y => hRaw (clip p) (clipPrecision_mem a p) y)
  exact hF

end
end ColdStartV13.VisitActualWindowPositionAdjoint


#print axioms ColdStartV13.VisitActualWindowPositionAdjoint.actual_position_adjoint_from_window_jets_all

