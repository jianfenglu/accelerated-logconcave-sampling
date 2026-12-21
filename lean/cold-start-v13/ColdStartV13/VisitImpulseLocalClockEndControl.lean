import ColdStartV13.VisitImpulseLocalClockNativePointPrice
import ColdStartV13.VisitImpulseLocalClockOmegaJoint
import ColdStartV13.VisitCoefficientActualLocalOrigin

/-! Exact Ω price of the projected observed position defect and local
remainder at coefficient one. Each square is compared individually to
its original native endpoint energy. -/
namespace ColdStartV13.VisitImpulseLocalClockEndControl
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitImpulseLocalClockOmegaJoint
open ColdStartV13.VisitImpulseLocalClockNativeParameters
open scoped ENNReal
noncomputable section
variable {d:ℕ}

def budget (C:Data d) (step:ℕ) (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d)))
    (Ipos:ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal C.a*(C.maximum step Λ+Ipos+
    ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*ClockScheduledHstarPrice.Data.excess Λ ν+
    ENNReal.ofReal ((base C)⁻¹^2))+
    (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos

theorem average : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure ((V (Fin d))×(V (Fin d)))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀ t:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (_ht:t∈Icc (0:ℝ) 1)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (b:Bool),
    let F:=fun s x p=>if b then deltaSq C Λ i a ζ (clip (1/16) s) x p t else
      residualSq C Λ i a ζ (clip (1/16) s) x p t
    avg C step Λ F≤budget C step Λ ν Ipos :=by
  obtain ⟨Amin,HA⟩:=VisitCoefficientActualLocalOrigin.manuscript
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ t ht₀ ht i a ζ b F
  let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
  let f:Field:=if b then .vel else .residual
  refine le_trans ?_ (HA C hA step (t:=t₀) ht₀ u i a true f Λ ν hKL Ipos ζ (C.maximum step Λ) Ipos
    (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)) (ClockScheduledHstarPrice.Data.excess Λ ν))
  unfold avg
  apply lintegral_mono_ae
  filter_upwards [support_length C step] with s hs
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro p
  cases b
  · simpa only [F,f,Bool.false_eq_true,ite_false,clip_eq hs] using
      (VisitImpulseLocalClockNativePointPrice.residual_end C Λ x i a ζ s (max 10 p) ht).le
  · simpa only [F,f,ite_true,clip_eq hs] using
      VisitImpulseLocalClockNativePointPrice.delta_end C Λ x i a ζ s (le_max_left 10 p) ht

end
end ColdStartV13.VisitImpulseLocalClockEndControl
#print axioms ColdStartV13.VisitImpulseLocalClockEndControl.average
