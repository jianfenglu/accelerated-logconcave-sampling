import ColdStartV13.V0808TimeTerminalSampled

/-! Same sampled clock × length, rough ENN estimate on the *whole*
bounded precision interval; useful before taking toReal, for Tonelli. -/
namespace ColdStartV13.V0808TimeTerminalBody
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectT4OuterSample (sampledMeasure)
open ColdStartV13.V0808TimeTerminalSampled (H supported)
noncomputable section

theorem original :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ),
      let Λ := phaseLaw C.frame depth ξ hist (step+1)
      letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
      let I := fisher C depth ξ hist step
      let K := Data.excess Λ (heatLaw (V0808OldPositionFisher.prior C) 1)
      ∀ᵐ z ∂sampledMeasure d step,∀ (p : ℝ), 10≤p → p≤endPoint C.L+6 →
        H C Λ I z.1 z.2 p ≤ ENNReal.ofReal
          (2*I.toReal+(2*((C.q⁻¹)^660*(1+K.toReal))+(C.q⁻¹)^106*K.toReal)) := by
  obtain ⟨A,hA⟩ := V0808TimeTerminalHEB.original
  refine ⟨A,?_⟩
  intro d C hCA i a u depth ξ hξ hist step Λ I K
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  filter_upwards [supported d step] with z hz
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hz.2
  let D : Inputs d := ⟨C,depth,ξ,hist,step,C.H-1+1,VisitTerminalAllLabels.size C.p (C.H-1),
    0,g,0,VisitTerminalAllLabels.paths C.p (C.H-1)⟩
  have hP : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  intro p hp hu
  have hh := hA D hCA i a u hξ hP hz.1 hp hu
  change H C Λ I z.1 (VisitOuterArithmetic.sampleLength (1/16) g 0) p≤_ at hh
  rwa [hg] at hh

end
end ColdStartV13.V0808TimeTerminalBody
#assert_standard_axioms ColdStartV13.V0808TimeTerminalBody.original
