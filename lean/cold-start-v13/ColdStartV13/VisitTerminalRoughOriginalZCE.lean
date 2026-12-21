import ColdStartV13.VisitTerminalRoughZCE
import ColdStartV13.VisitTerminalRoughBPRawDensity

namespace ColdStartV13.VisitTerminalRoughOriginalZCE
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalPaddedFrame (ldir)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualPhaseMomentumL2 (continuous_score)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.VisitTerminalRowMarkMoments (idFour)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitObservedPhaseWhite
open scoped ENNReal ContDiff NNReal Gradient
noncomputable section
set_option maxHeartbeats 900000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

/-- No conditional version or fresh-law premise remains: the actual
original β=1 tape and its selected finite-p likelihood produce the
correct normalized spare CE on literal hi. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    {m : ℕ} (e : (paddedRows grid H nw g₁ g₂).length=m)
    (C : State d (m+1)≃State d (m+1)) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hS : ∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (hT : ∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w)
    (f : State d (m+1)→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x)
    (J : X→ℝ) {K : NNReal} (hJ : LipschitzWith K (gradient J)) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    let β := precisionGain p
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (i.cast e.symm)
    let b := observedColumn (spareCompletion η) (Fin.last m) β
    let μ := (reindex (congrArg (·+1) e) (inputLaw F depth ξ hist step H nw time g₁ g₂ paths ζ)).map C
    let O := hi (fun x : State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let W := observedMark k p b C
    IsProbabilityMeasure μ → HasMoment μ → fourth μ f≠⊤ →
    μ=densityLaw (vol d (m+1)) f → (∑j,(η j)^2)≤1/128 →
    (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)
      = densityLaw (stdGaussian (Joint X)) k →
    MemLp ((W ∘ unpack) ∘ O) 2 (μ.prod γ) →
    (μ.prod γ)[(momentum f (ldir η) ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ]
      (W ∘ unpack ∘ O) := by
  intro Λ β η b μ O W hμP hm h4 hμ hη hLaw hW
  let : IsProbabilityMeasure μ := hμP
  let Γ := reindex (congrArg (·+1) e) (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p)
  have hΓ := VisitTerminalRoughBPRawDensity.actual F depth ξ hist step H nw time hg
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk e hLaw
  have hPush := VisitStackAuxiliaryBPReindex.actual F depth ξ hist step H nw time
    g₁ g₂ paths ζ p e C hC.continuous hS hT
  exact VisitTerminalRoughZCE.actual P hr η hη hp k hk hkP C hC hI hS hT μ hm f hf hfP h4 hμ
    J hJ Γ hΓ hPush hW
end
end ColdStartV13.VisitTerminalRoughOriginalZCE
#print axioms ColdStartV13.VisitTerminalRoughOriginalZCE.actual
