import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainCompactProjectedSource
import ColdStartV13.V0808GainNativeSpareShift
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.VisitTraceExtension

/-! Literal scheduled old likelihood, history, previous source and exact
fitted native chart. The upper moment and physical low conditional mean
are consequences, not external assumptions on k or an equivalent chart. -/
namespace ColdStartV13.V0808GainNativeProjection
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace InformationTheory
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.V0808GainCompactDisintegration
open ColdStartV13.V0808GainCompactCanonicalMark (filled)
open ColdStartV13.V0808GainCompactSideMark (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitTraceExtension
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {d grid H h m rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (r : Slots (n+1) m) (hr : r.rows.Nodup) (hof : (Fin.last n)∉r.rows)
    (e : Tape X m≃Tape X m) (he : ContDiff ℝ 3 e) (hi' : ContDiff ℝ 3 e.symm)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v) :
    let Λ := phaseLaw F depth ξ history (step+1)
    let θ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history step) (baseLaw rows (depth+1) d) θ
      (frozenImpulse F depth (history step).1 (history step).2)
    let k := V0808CanonicalOldLikelihood.canonical P θ ξ
    let E := chart r hr e
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E (VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi').1.continuous ρ (stdGaussian A)
    let K := sourceSpareKernel M.condKernel (fun _=>c) m v
    let z := fun b=>observedMark (k b) b (column (hH ▸ ζ : Reduction grid (h+1)) s b) E ∘ filled (Fin.last n)

    letI : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
      ((contraction η).continuous.measurable.comp (VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi').2.continuous.measurable) v
    let R := retainedSwap M.fst
    letI := retainedSwap_prob M.fst
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K

    ∀ᵐ a ∂R.fst,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun w : X×X=>z p ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R.condKernel a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      let Y := fun w : X×(X×X)=>(w.1,observedPair (ouPrecisionClock c v p) w.2)
      MemLp ψ 2 ((R.condKernel ⊗ₖ κ) a) ∧
        μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y] =ᵐ[μ] φ ∘ Y := by
  intro Λ θ P k E
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let : IsProbabilityMeasure (heatLaw μ 1) := isProbabilityMeasure_heatLaw μ 1
  have hk' := V0808CanonicalOldLikelihood.actual F depth hξ history step
  have hJ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi'
  obtain ⟨hsp,ht⟩ := V0808GainNativeSpareShift.chart_spare r hr e (Fin.last n) hof
  exact V0808GainCompactProjectedSource.actual Λ (heatLaw μ 1)
    (V0808GainOldEntropy.actual F depth hξ history step μ) hg ζ hH hs E
    hJ.1.continuous hJ.2.continuous hsp ht hp hpv k (fun j hj=>(hk'.2 j hj).1)
    (fun j hj=>(hk'.2 j hj).2.1) (fun j hj=>(hk'.2 j hj).2.2)

end
end ColdStartV13.V0808GainNativeProjection
#assert_standard_axioms ColdStartV13.V0808GainNativeProjection.actual
#print axioms ColdStartV13.V0808GainNativeProjection.actual
