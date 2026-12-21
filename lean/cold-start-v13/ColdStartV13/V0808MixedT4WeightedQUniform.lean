import ColdStartV13.V0808MixedT4WeightedQ
import ColdStartV13.V0808DirectCenteredUpperFourthUniform

/-! The same literal proof and coefficient, with one dimension-independent witness before the dimension binder. -/
namespace ColdStartV13.V0808MixedT4WeightedQUniform
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal MeasureTheory Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitMomentumRegression
  (absoluteGain physicalMomentumLaw physical_law_is_absolute_observation)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitJointSpectralScore (joint_weighted_spectral_score)
open ColdStartV13.VisitActualSpareSpectralTail (actual_spare_spectral_fourth)
open ColdStartV13.VisitSpectralTailDecay (threshold spectral_tail_negligible_log)
open ColdStartV13.VisitReducedInitialRow (paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced_mass)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face literal_face)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808DirectCenteredUpperScore (centered)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4WeightedQ (canonical from_selected reassoc)
noncomputable section

set_option maxHeartbeats 900000 in
theorem canonical_bill :
    ∃ B : ℕ, ∀ {d : ℕ} (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
      (step time : ℕ) (g₁ g₂ : ℝ), let D := canonical C depth hist step time g₁ g₂
      ∀ {t a v : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
        (_ha : 10≤a) (_hav : a≤endPoint C.L) (_hv : v∈Icc (a+2) (a+3)) (_hd : 0<d)
        (E : D.Ambient≃D.Ambient) (_he : D.Chart t E) (rv : D.Factor E v)
        (χ : ℝ→ℝ) (_hχ : Measurable χ) (_hχB : ∀ p,0≤χ p ∧ χ p≤1)
        (S : ((Space d)×D.Erased)×(Space d)→(Space d→L[ℝ]Space d)) (_hS : Measurable (fun q=>‖S q‖)),
        (∀ᵐ r ∂retained D E,∀ o,
          S (r,o)=physicalClockOperator ((K D rv) r) χ D.retainedMass a (a+1) v o) →
        let μ := D.fullLaw E v
        let U := D.highFaceMark t rv.fullDensity ∘ face D.spare
        let V := fun y=>‖S (split D.spare y)‖^2*‖U y‖^2
        Integrable V μ ∧
          (∫ y,V y ∂μ) ≤ ((threshold ((B:ℝ)+8) C.L v)^2+2)*(∫ y,‖U y‖^2 ∂μ) +
            8*(2:ℝ)^(-4*(C.L:ℝ)) := by
  obtain ⟨B,h4⟩ := V0808DirectCenteredUpperFourthUniform.actual
  refine ⟨B,?_⟩
  intro d C depth hist step time g₁ g₂ D t a v ht ha hav hv hd E he rv χ hχ hχB S hS hOp
  have hv0 : 10≤v := by linarith [hv.1]
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hPaths : Function.Injective D.paths := paths_inj C.p (C.H-1)
  have hU := V0808MixedT4UpperL2.actual D hξ hPaths ht hv0 E he rv
  have hF := h4 C depth hist step time g₁ g₂ D.reference ht hv0 D.reduction
    (fun j=>(D.reduction_bounds j).1) (fun j=>(D.reduction_bounds j).2) E he rv
  let J := fun r : (Space d)×D.Erased=>gradient (D.heatField t r.2) r.1
  let W := centered D.spare rv.fullDensity (D.heatField t)
  have hW : ∀ q : ((Space d)×D.Erased)×Space d,
      W (reassoc D q)=D.highFaceMark t rv.fullDensity (reassoc D q)-J q.1 :=
    fun _=>rfl
  have hB : (∫ q,‖W q‖^4 ∂(D.fullLaw E v).map (face D.spare))≤(2:ℝ)^((D.C.L:ℝ)*(B:ℝ)) := by
    rw [←Nat.cast_mul,Real.rpow_natCast]
    exact hF.2.2
  have hB₀ : (0:ℝ)≤(B:ℝ) := Nat.cast_nonneg B
  exact from_selected D (t:=t) (a:=a) (v:=v) rv S hS J W hW hU.1 hU.2
    hF.2.1 (B:=(B:ℝ)) hB₀ hB ha hav hv hd χ hχ hχB hOp


end
end ColdStartV13.V0808MixedT4WeightedQUniform
#assert_standard_axioms ColdStartV13.V0808MixedT4WeightedQUniform.canonical_bill
