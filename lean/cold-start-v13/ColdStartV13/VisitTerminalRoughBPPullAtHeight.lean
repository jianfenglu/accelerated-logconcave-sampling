import ColdStartV13.VisitTerminalRoughBPPull

namespace ColdStartV13.VisitTerminalRoughBPPullAtHeight
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitStackAuxiliaryFullLabels (paths)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonMomentStep ColdStartV13.ClockScheduledRetainedColumn
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {d grid rows h H : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- The exact B_p test transfer written at the coefficient theorem's
native height H rather than h+1. This only eliminates the genuine
dependent size equality. In particular the full conditional integrates
in the actual Hard source array, not a newly specified density. -/
theorem actual (F : Frame rows q L X) (depth:ℕ) (ξ:ℝ) (hist:ℕ→ℝ×ℝ)
    (step time:ℕ) (hg:1≤grid) (hH:H=h+1) (g₁ g₂:ℝ) (ζ:Reduction grid H)
    {p:ℝ}(hp:10≤p) :
    let n := (paddedRows grid (h+1) (Wn grid h) g₁ g₂).length
    let m := physicalCount grid h+Wn grid h
    let e : n=m := paddedRows_length grid (h+1) (Wn grid h) g₁ g₂
    let hh := congrArg (·+1) e
    let ζh : Reduction grid (h+1) := hH ▸ ζ
    let ζ' := fun i=>reduceAt ζh (i.cast e)
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid (h+1) (Wn grid h) g₁ g₂) ζ' (i.cast e.symm)
    ∀(C:State d (m+1)≃State d (m+1)) (_c:Continuous C)
      (_hs:∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
      (_ht:∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w),
    let μ := (reindex hh (inputLaw F depth ξ hist step (h+1) (Wn grid h) time g₁ g₂
      (paths grid h) ζ')).map C
    let O := hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x)
      (peek (Fin.last m)) η p
    let Λ := phaseLaw F depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
    let β := precisionGain p
    let b := full β (retained grid H ζ (sampleLength (1/16) g₁ g₂))
    let hArr : Total grid H+1=Total grid (h+1)+1 := congrArg (fun t=>Total grid t+1) hH
    ∀(G:Block d m→ℝ≥0∞),Measurable G →
      (∫⁻ z,G (O z) ∂μ.prod (stdGaussian X))=
        ∫⁻ x,∫⁻ y,G (pack (C (x,keep (select (p:=grid) (h:=h)) (hArr ▸ y))))
          ∂(sourceRetainedJoint (Λ.condKernel x) (axis β b) β).fst ∂Λ.fst := by
  subst H
  exact VisitTerminalRoughBPPull.actual F depth ξ hist step time hg g₁ g₂ ζ hp
end
end ColdStartV13.VisitTerminalRoughBPPullAtHeight

#print axioms ColdStartV13.VisitTerminalRoughBPPullAtHeight.actual

