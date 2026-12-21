import ColdStartV13.KernelEntropyMeasurable
import ColdStartV13.VisitEdropSampledKernelEntropy

/-! Literal pre-refresh entropy from manuscript (agg), not the weaker
post-refresh bound. This exact Bochner conversion leaves the same
fixed native signed clock endpoint right-hand side. -/
namespace ColdStartV13.VisitEdropPreNoiseAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitImpulseNativeRootAvLog
open ColdStartV13.VisitImpulseNativeEntropyClockTerms
open ColdStartV13.VisitGaussianSupply ColdStartV13.OuterTableColumns
open ColdStartV13.RandomLengthDisintegration ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail ColdStartV13.KernelEntropyMeasurable
open scoped BigOperators ENNReal ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def entropy (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep : ℕ) (s : ℝ) : ℝ≥0∞ :=
  klDiv (preNoiseKernel C.frame depth ξ (jstep+1) (pastLengths (jstep+1) history,s))
    ((heatLaw (ref C) (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X))

theorem measurable_entropy (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep : ℕ) :
    Measurable (entropy C depth ξ history jstep) := by
  let ν := ref C
  let : IsProbabilityMeasure ν := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let K : Kernel (HistoryLength (jstep+1)) (X×X) :=
    heatParameterKernel (Kernel.const (HistoryLength (jstep+1)) ν)
      (fun a=>1-((1/2:ℝ)*a.2)^2) (by fun_prop) ×ₖ
        Kernel.const (HistoryLength (jstep+1)) (stdGaussian X)
  let : IsMarkovKernel K := by unfold K; infer_instance
  have hK := kernelKL_measurable (preNoiseKernel C.frame depth ξ (jstep+1)) K
  have he : entropy C depth ξ history jstep = fun s=>
      klDiv (preNoiseKernel C.frame depth ξ (jstep+1) (pastLengths (jstep+1) history,s))
        (K (pastLengths (jstep+1) history,s)) := by
    funext s
    unfold entropy K
    rw [Kernel.prod_apply,heatParameterKernel_apply,Kernel.const_apply,Kernel.const_apply]
  rw [he]
  exact hK.comp (measurable_const.prodMk measurable_id)

theorem actual (C : Data d) (hH : h+1=C.H) (hh : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let old := klDiv Λ ((heatLaw (ref C) 1).prod (stdGaussian X))
    old≠⊤ →
    let ζ : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩
    let W := fun v : Realization d×ℝ=>
      VisitImpulseNativeRootOuterEndpoint.endpoint (h:=h) C ξ history jstep time step v+
        ∑ u : N C.p h,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step (root C u) (addr C hH u) ζ v
    let A := entropy C h ξ history jstep
    (∀ᵐ s ∂VisitLengthDensity.law d step,A s<⊤) ∧
    Integrable (fun s=>(A s).toReal) (VisitLengthDensity.law d step) ∧
    (∫ s,(A s).toReal ∂VisitLengthDensity.law d step)-old.toReal ≤
      ∫ o,∫ u,W (o,u) ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d := by
  intro Λ old hOld ζ W A
  obtain ⟨hFin,hPay⟩ := VisitEdropSampledKernelEntropy.actual C hH hh ξ history jstep time step hOld
  have hFin' : (∫⁻ s,A s ∂VisitLengthDensity.law d step)≠⊤ := hFin
  have hM : Measurable A := measurable_entropy C h ξ history jstep
  refine ⟨ae_lt_top hM hFin',integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFin',?_⟩
  rw [integral_toReal hM.aemeasurable (ae_lt_top hM hFin')]
  exact hPay

end
end ColdStartV13.VisitEdropPreNoiseAverage
#print axioms ColdStartV13.VisitEdropPreNoiseAverage.measurable_entropy
#print axioms ColdStartV13.VisitEdropPreNoiseAverage.actual
