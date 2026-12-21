import ColdStartV13.VisitInitialEntropyRawAvPrice
import ColdStartV13.VisitInitialEntropyJointTimeKernel

namespace ColdStartV13.VisitInitialEntropyRawSampleFactor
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
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitInitialEntropyRawAvPrice
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Exact single original Gaussian length realization and finite precision, before
averaging. This is the literal factorization to the canonical selected
hhat_A·Delta conditional law, using only the true phase likelihood. -/
theorem sample_factor (C : Data d) (hH : h+1=C.H)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep step time : ℕ) (k : ℝ→Joint X→ℝ) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    (∀w≥10,ContDiff ℝ 2 (k w) ∧ (∀y,0<k w y) ∧
      (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k w)) →
    ∀ (o : Realization d) (w : ℝ),
      rawLag (h:=h) C t θ depth ξ history jstep step time k o (max 10 w)=
        ∫⁻ x,absProduct C t Λ (fun _=>⟨1,by simp⟩) (sample step o) x (max 10 w) ∂Λ.fst := by
  intro Λ hk o w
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

#print axioms sample_factor
end
end ColdStartV13.VisitInitialEntropyRawSampleFactor

namespace ColdStartV13.VisitInitialEntropyJointRaw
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
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitInitialEntropyRawAvPrice
open ColdStartV13.VisitInitialEntropyRawSampleFactor ColdStartV13.VisitInitialEntropyLiteralSlot
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- The exact original raw product with the selected time-chart presentation
eliminated by a proved pointwise identity. The raw law still uses the
original Gaussian sample and finite precision, no re-draw. -/
def literalRawLag (C : Data d) (t : ℝ) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step time : ℕ) (k : ℝ→Joint X→ℝ) (o : Realization d) (w : ℝ) : ℝ≥0∞ :=
  let g₁ := readScalar o step 0
  let g₂ := readScalar o step 1
  let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
  let β := precisionGain w
  let a := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
  let b := observedColumn (spareCompletion a) (Fin.last n) β
  let s := sampleLength (1/16) g₁ g₂
  let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) (fun _=>1) w
  ∫⁻ y,literalSlot C t y.1 s (readBlock 0 y.2) (rawZ (k w) w b y) ∂μ

theorem raw_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step time : ℕ) (k : ℝ→Joint X→ℝ) (o : Realization d) (w : ℝ) :
    rawLag (h:=h) C t θ depth ξ history jstep step time k o w =
      literalRawLag (h:=h) C t depth ξ history jstep step time k o w := by
  unfold rawLag literalRawLag
  apply lintegral_congr
  intro y
  exact original C ht θ hθ _ _ _ _

/-- Factor the true chosen old phase likelihood and original marked product
through the jointly measurable physical expectation, without a jointly
selected θ or a jointly measurable choice of likelihood representation. -/
theorem factor (C : Data d) (hH : h+1=C.H) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep step time : ℕ) (k : ℝ→Joint X→ℝ) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    (∀w≥10,ContDiff ℝ 2 (k w) ∧ (∀y,0<k w y) ∧
      (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k w)) →
    ∀ (o : Realization d) (w : ℝ),
      literalRawLag (h:=h) C t depth ξ history jstep step time k o (max 10 w)=
        ∫⁻ x,VisitInitialEntropyJointKernel.fibre C t Λ (fun _=>⟨1,by simp⟩)
          (sample step o) x (max 10 w) ∂Λ.fst := by
  intro Λ hk o w
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  rw [←raw_eq C ht θ hθ depth ξ history jstep step time k o (max 10 w)]
  rw [sample_factor C hH ht θ hθ depth hξ history jstep step time k hk o w]
  apply lintegral_congr
  intro x
  exact VisitInitialEntropyJointKernel.physical_eq C ht Λ _ _ x (le_max_left _ _) θ hθ

#print axioms raw_eq
#print axioms factor
end
end ColdStartV13.VisitInitialEntropyJointRaw
