import ColdStartV13.VisitInitialEntropyRawProduct
import ColdStartV13.VisitInitialEntropyProductBorel
import ColdStartV13.VisitInitialEntropyActualSampleFubini
import ColdStartV13.VisitActualUniformGainLikelihood

namespace ColdStartV13.VisitInitialEntropyRawAvPrice
open Set Finset MeasureTheory ProbabilityTheory InformationTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitLengthOmega
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitInitialEntropyOriginalFibre ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.VisitInitialEntropyRawProductMeas ColdStartV13.VisitTerminalCharts
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientIntegratedTable
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitController ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitCoefficientInitialNativeLag
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def rawLag (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step time : ℕ) (k : ℝ→Joint X→ℝ) (o : Realization d) (w : ℝ) : ℝ≥0∞ :=
  let g₁ := readScalar o step 0
  let g₂ := readScalar o step 1
  let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
  let β := precisionGain w
  let a := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
  let b := observedColumn (spareCompletion a) (Fin.last n) β
  let s := sampleLength (1/16) g₁ g₂
  let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) (fun _=>1) w
  ∫⁻ y,slotProduct C t y.1 s θ (readBlock 0 y.2) (rawZ (k w) w b y) ∂μ

/-- Native initial physical lag defect averaged over the actual
Gaussian length and precision bracket. The true raw likelihood
family is exposed and selected from the manuscript's certified
native density, not assumed alongside an unrelated coefficient test. -/
theorem manuscript : ∃Amin:ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
    (_u : C.ClockChoice) (θ : (Space d)→(Space d)≃ᵐ(Space d)) (_hθ : Matches C t θ)
    (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let T:=C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
    ∃k:ℝ→Joint (Space d)→ℝ,
      (∀w≥10,ContDiff ℝ 2 (k w) ∧ (∀y,0<k w y) ∧
        (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint (Space d))) (k w)) ∧
      (∫⁻ o,∫⁻ w,rawLag (h:=h) C t θ depth ξ history jstep step time k o (max 10 w)
          ∂bracketMeasure C.L ∂baseMeasure d)≤ENNReal.ofReal C.a*
        (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹)*T := by
  obtain ⟨Amin,hAmin⟩ := VisitInitialEntropyLagPrice.selected
  refine ⟨Amin,?_⟩
  intro d h C hA hH i a t ht u θ hθ depth ξ hξ history jstep step time ν _ Ipos Λ hKL T
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  classical
  have hExists (w : ℝ) := actual_uniform_gain_likelihood (grid:=C.p) C.frame depth hξ history jstep
    (p:=max 10 w) (le_max_left _ _)
  let k := fun w=>Classical.choose (hExists w)
  have hk (w : ℝ) (hw : 10≤w) : ContDiff ℝ 2 (k w) ∧ (∀ y,0<k w y) ∧
      (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint (Space d))) (k w) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := Classical.choose_spec (hExists w)
    have h₃' :
        (momentumObservedLaw Λ (precisionGain (max 10 w))
          (√(1-(precisionGain (max 10 w))^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint (Space d))) (k w) := h₃
    rw [max_eq_right hw] at h₃'
    exact ⟨h₁,h₂,h₃'⟩
  refine ⟨k,hk,?_⟩
  let ζ : Reduction C.p C.H := fun _=>⟨1,by simp⟩
  have hF := VisitInitialEntropyProductBorel.actual C ht Λ ζ θ hθ
  have hE (o : Realization d) (w : ℝ) :
      rawLag (h:=h) C t θ depth ξ history jstep step time k o (max 10 w)=
        ∫⁻ x,absProduct C t Λ ζ (sample step o) x (max 10 w) ∂Λ.fst := by
    let p := max 10 w
    have hp : 10≤p := le_max_left _ _
    obtain ⟨hk₁,hk₂,hk₃⟩ := hk p hp
    let g₁ := readScalar o step 0
    let g₂ := readScalar o step 1
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let b := observedColumn (spareCompletion (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂))
      (Fin.last n) (precisionGain p)
    let s := sample step o
    have hm := (VisitInitialEntropyRawProductMeas.actual C ht θ hθ (k p) hk₁ hk₂ p s b).measurable
    exact VisitInitialEntropyRawProduct.actual C hH ht depth hξ history jstep time g₁ g₂ hp θ hθ (k p)
      hk₁ hk₂ hk₃ hm
  rw [VisitInitialEntropyActualSampleFubini.actual C step Λ (absProduct C t Λ ζ)
    (rawLag (h:=h) C t θ depth ξ history jstep step time k) hF hE]
  exact hAmin C hA i a step ht u Λ ν hKL Ipos ζ

#print axioms manuscript
end
end ColdStartV13.VisitInitialEntropyRawAvPrice
