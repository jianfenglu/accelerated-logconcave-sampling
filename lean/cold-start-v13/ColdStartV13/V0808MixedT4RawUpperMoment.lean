import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.VisitNativeObservedMoment

/-! Qualitative exponential-square moment on the exact original
scheduled upper ambient observation, after the chosen original chart. -/
namespace ColdStartV13.V0808MixedT4RawUpperMoment
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GainActualForwardClock ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ExponentialSquareMoment (HasMoment map_of_linear_growth)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
noncomputable section
variable {d : ℕ}

theorem law_hasMoment (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    HasMoment (D.fullLaw E v) := by
  let C := D.C
  obtain ⟨A,θ,hAθ,hθForm,_,_,_,_,hOn,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual C ht D.root E he
  have h90 : 90≤C.A := by have := C.hA; omega
  have hFt : (C.frame.rootBound:ℝ)=rowBound C.p C.q := by
    unfold Data.frame posteriorFrame scheduledFrame
    generalize scheduled_row_inputs h90 C.k16 (show C.k=2^C.s from rfl) C.cut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩
    rfl
  obtain ⟨_,_,_,_,hGrow,_⟩ :=
    V0808InitialObservedChartEnvelope.actual C.frame C.p1 ht D.root E A hFt
      (fun x z=>(hAθ x z).trans (hθForm x z)) hE hEi hOn
  unfold Inputs.fullLaw
  exact map_of_linear_growth hE.continuous.measurable
    (VisitNativeObservedMoment.actual_raw_moment C.frame D.depth hξ D.hist D.step
      D.H D.nw D.time C.p1 D.g₁ D.g₂ D.paths hpaths D.reduction
      (fun i=>(D.reduction_bounds i).1) (fun i=>(D.reduction_bounds i).2) hv) hGrow

end
end ColdStartV13.V0808MixedT4RawUpperMoment
#assert_standard_axioms ColdStartV13.V0808MixedT4RawUpperMoment.law_hasMoment
