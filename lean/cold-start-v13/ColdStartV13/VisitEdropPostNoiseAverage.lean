import ColdStartV13.VisitEdropPostNoiseKernel
import ColdStartV13.VisitEdropPostNoiseKL
import ColdStartV13.VisitEdropSampledKernelEntropy

namespace ColdStartV13.VisitEdropPostNoiseAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGaussianDirection
open ColdStartV13.RandomLengthDisintegration
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitGaussianSupply
open ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeRootAvLog
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.OuterTableColumns
open ColdStartV13.VisitEdropPostNoiseKernel
open scoped ENNReal BigOperators
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d

private theorem length_support (d step : ℕ) : ∀ᵐ s ∂VisitLengthDensity.law d step,
    s∈Icc (0:ℝ) (1/16) := by
  change ∀ᵐ s ∂(baseMeasure d).map (sample step),s∈Icc (0:ℝ) VisitLengthDensity.hi
  apply (ae_map_iff (p:=fun s : ℝ=>s∈Icc (0:ℝ) VisitLengthDensity.hi)
    (sample_measurable step).aemeasurable measurableSet_Icc).mpr
  exact ae_of_all _ (fun ω=>sampleLength_small (readScalar ω step 0) (readScalar ω step 1))

theorem at_length (F : Frame p q L X) (n : ℕ) {ξ : ℝ} (hξ : 0≤ξ)
    (ν : Measure X) [IsProbabilityMeasure ν] (j : ℕ) (a : HistoryLength j)
    (hS : a.2∈Icc (0:ℝ) (1/16)) :
    afterEntropy F n ξ ν j a ≤ beforeEntropy F n ξ ν j a := by
  unfold afterEntropy beforeEntropy
  rw [eval,reference_eval]
  exact VisitEdropPostNoiseKL.fixed _ ν (by linarith [hS.1]) (by linarith [hS.2]) hξ

/-- Exact actual scalar-length averaged post-refresh entropy, finite and
paid by the original static signed root and local log endpoints.
This is a consequence of data processing, not the quantitative drop
or the (Q)-cancellation estimate of §6.5. -/
theorem actual (C : Data d) (hH : h+1=C.H) (hh : h≤C.k) {ξ : ℝ} (hξ : 0≤ξ)
    (history : ℕ→ℝ×ℝ) (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let ν := ref C
    let old := klDiv Λ ((heatLaw ν 1).prod (stdGaussian X))
    old≠⊤ →
    let ζ : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩
    let B := fun s : ℝ=>afterEntropy C.frame h ξ ν (jstep+1) (pastLengths (jstep+1) history,s)
    let W := fun v : Realization d×ℝ=>
      VisitImpulseNativeRootOuterEndpoint.endpoint (h:=h) C ξ history jstep time step v+
        ∑ u : N C.p h,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step
          (VisitImpulseNativeEntropyClockTerms.root C u) (VisitImpulseNativeEntropyClockTerms.addr C hH u) ζ v
    Integrable (fun s=>(B s).toReal) (VisitLengthDensity.law d step) ∧
    (∫ s,(B s).toReal ∂VisitLengthDensity.law d step)-old.toReal ≤
      ∫ o,∫ u,W (o,u) ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d := by
  intro Λ ν old hOld ζ B W
  let : IsProbabilityMeasure ν := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let A := fun s : ℝ=>beforeEntropy C.frame h ξ ν (jstep+1) (pastLengths (jstep+1) history,s)
  have hAeq : A = fun s : ℝ=>klDiv
      (preNoiseKernel C.frame h ξ (jstep+1) (pastLengths (jstep+1) history,s))
      ((heatLaw ν (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X)) := by
    funext s
    unfold A beforeEntropy
    rw [reference_eval]
    change klDiv _ ((heatLaw ν (1-(s/2)^2)).prod (stdGaussian X))=_
    rw [show s/2=(1/2:ℝ)*s by ring]
  obtain ⟨hFin,hBound⟩ := VisitEdropSampledKernelEntropy.actual C hH hh ξ history jstep time step hOld
  have hFinA : (∫⁻ s,A s ∂VisitLengthDensity.law d step)≠⊤ := by rw [hAeq]; exact hFin
  have hBoundA : (∫⁻ s,A s ∂VisitLengthDensity.law d step).toReal-old.toReal≤
      ∫ o,∫ u,W (o,u) ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d := by
    rw [hAeq]
    exact hBound
  have hDom : (∫⁻ s,B s ∂VisitLengthDensity.law d step)≤∫⁻ s,A s ∂VisitLengthDensity.law d step := by
    apply lintegral_mono_ae
    filter_upwards [length_support d step] with s hs
    exact at_length C.frame h hξ ν (jstep+1) (pastLengths (jstep+1) history,s) hs
  have hFinB := ne_top_of_le_ne_top hFinA hDom
  have hM : Measurable B := (afterEntropy_measurable C.frame h ξ ν (jstep+1)).comp
    (measurable_const.prodMk measurable_id)
  refine ⟨integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFinB,?_⟩
  rw [integral_toReal hM.aemeasurable (ae_lt_top hM hFinB)]
  exact (sub_le_sub_right (ENNReal.toReal_mono hFinA hDom) _).trans hBoundA

end
end ColdStartV13.VisitEdropPostNoiseAverage
#print axioms ColdStartV13.VisitEdropPostNoiseAverage.at_length
#print axioms ColdStartV13.VisitEdropPostNoiseAverage.actual
