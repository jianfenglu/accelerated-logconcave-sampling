import ColdStartV13.VisitTerminalRoughBPFisher

namespace ColdStartV13.VisitTerminalRoughBPRawDensity
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitActualMixedArrayDensity (actual_mixed_observed_isometry)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas mapped_raw)
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open scoped ENNReal Gradient ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1050000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

/-- The finite-p native raw density with any already selected
likelihood k, on the literal cast of the original sampled tape. -/
theorem actual (F:Frame rows q L X)(depth:ℕ)(ξ:ℝ)(hist:ℕ→ℝ×ℝ)(step H nw time:ℕ)
    (hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))(hpaths:Function.Injective paths)
    (ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ₀:∀i,0≤ζ i)(hζ₁:∀i,ζ i≤1)
    {p:ℝ}(hp:10≤p)(k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)
    {m:ℕ}(e:(paddedRows grid H nw g₁ g₂).length=m) :
    let Λ:=phaseLaw F depth ξ hist (step+1)
    let β:=precisionGain p
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (i.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    reindex (congrArg (·+1) e) (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p) =
      densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (m+1) d)))
        (fun z=>k (WithLp.toLp 2 (rawRead b z))) := by
  subst m
  intro Λ β ν η b hK
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let f:=fun z:Joint X=>stdDensity z*k z
  have hf:Measurable f:=stdDensity_contDiff.continuous.measurable.mul hk.continuous.measurable
  have hLawF : densityLaw (stdGaussian (Joint X)) k=densityLaw volume f := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal
      hk.continuous.measurable.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (stdDensity_pos z).le).symm
  have hn := native_likelihood_from_retained Λ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
    hp f hf (hK.trans hLawF)
  refine hn.trans ?_
  congr 1
  funext z
  let w:=WithLp.toLp 2 (rawRead b z)
  change (stdDensity w*k w)/stdDensity w=k w
  field_simp [(stdDensity_pos w).ne']

end
end ColdStartV13.VisitTerminalRoughBPRawDensity
#print axioms ColdStartV13.VisitTerminalRoughBPRawDensity.actual
