import ColdStartV13.VisitInitialEntropyOriginalFibre
import ColdStartV13.VisitInitialEntropyRawFibre
import ColdStartV13.VisitInitialRawMarkDerivative

namespace ColdStartV13.VisitInitialEntropyRawProduct
open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter WithLp Set InnerProductSpace
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitInitialEntropyRawFibre ColdStartV13.VisitInitialEntropyOriginalFibre
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitController
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitCoefficientInitialNativeLag
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Integrate the exact true raw score residual. The phase likelihood
identity is the one supplied by actual native RawMarkDerivative.
Measurability here is only that of a joint raw smooth test; no
measurable version of a conditional momentum derivative is imposed. -/
theorem actual (C : Data d) (hH : h+1=C.H) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep time : ℕ)
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) (θ : X→X≃ᵐX) (hθ : Matches C t θ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hP : ∀y,0<k y) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let β := precisionGain w
    let a := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let s := sampleLength (1/16) g₁ g₂
    let ζ : Reduction C.p C.H := fun _=>⟨1,by simp⟩
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ (paths C.p h) (fun _=>1) w
    let T := fun y : State d (n+1)=>slotProduct C t y.1 s θ (readBlock 0 y.2) (rawZ k w b y)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    Measurable T →
    (∫⁻ y,T y ∂μ)=∫⁻ x,absProduct C t Λ ζ s x w ∂Λ.fst := by
  intro Λ n β a b s ζ μ T hK hT
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  have hRaw := VisitInitialEntropyRawFibre.actual C.frame depth hξ history jstep (h+1) (Wn C.p h) time C.p1
    g₁ g₂ (paths C.p h) (paths_inj C.p h) (fun _=>1) (fun _=>by norm_num) (fun _=>by norm_num) hw T hT
  have hr : VisitReducedArrayGainGeometry.reduced a (fun _=>1)=a := by
    funext i
    change (1:ℝ)*a i=a i
    exact one_mul _
  dsimp only at hRaw
  rw [show VisitReducedArrayGainGeometry.reduced
      (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) (fun _=>1)=a from hr] at hRaw
  change (∫⁻ y,T y ∂μ)=∫⁻ x,∫⁻ y,T (x,y) ∂(sourceRetainedJoint (Λ.condKernel x)
    (lift (d:=d) b) β).fst ∂Λ.fst at hRaw
  rw [hRaw]
  apply lintegral_congr_ae
  filter_upwards [fibre_score Λ hw k hk hP hK] with x hx
  rw [VisitInitialEntropyOriginalFibre.actual C hH ht Λ x time g₁ g₂ hw θ hθ]
  apply lintegral_congr
  intro y
  have hv (v : X) : vec k w (x,v)=z (Λ.condKernel x) β v := by
    unfold vec z
    rw [hx,normalizedMomentumScore,map_smul]
  change slotProduct C t x s θ (readBlock 0 y) (vec k w (x,(lift b).adjoint y))=
    slotProduct C t x s θ (readBlock 0 y) (z (Λ.condKernel x) β ((lift b).adjoint y))
  rw [hv]

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyRawProduct
