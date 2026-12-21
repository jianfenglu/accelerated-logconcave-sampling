import ColdStartV13.V0808InitialHeldScheduledFactors

set_option maxHeartbeats 1500000

namespace ColdStartV13.V0808InitialHeldScheduledUpper
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Gradient ENNReal BigOperators MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower physicalNoiseVariance)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitFullArrayChart (replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.GainActualForwardClock ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldPhysicalHighSplit (attenBefore)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitActualMixedGainTape (actualMixedTags taggedArray taggedArray_measurable)
open ColdStartV13.VisitGaussianSupply (baseMeasure Realization)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)

/-- Apply the already checked conditional derivative theorem to a typed
physical factor. The same positive density on Γ is used throughout. -/
theorem native_gradient {n : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0<r) (i j : Fin n) (hij : i≠j) (t : ℝ) {β : ℝ} (hβ : β^2<1)
    (Γ₁ Γ : Measure (State d n)) (rf : NativeFactor j β Γ₁ Γ) :
    let A := ArraySpace n d
    let R := lift (d:=d) (basis i)
    let f₁ := rf.unitDensity
    let f := rf.fullDensity
    let κ₁ := unitSpare j f₁
    let κ := fun a : A=>Kernel.sectR (swapSpare κ₁) a
    let V := (volume : Measure X)
    let B₁ := fun a : A=>∫ z : Z,f₁ (restore j (a,z)) ∂(V.prod V)
    let B := fun a : A=>∫ z : Z,f (restore j (a,z)) ∂(V.prod V)
    let J := fun (a : A) (x : X)=>-Real.log (density P r (x+t • R.adjoint a))
    let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/B₁ a)+J a x
    let U := fun (a : A) (z : Z)=>A₀ a z.1+ell (κ a z.1) β z.2
    ∀ᵐ y ∂Γ,
      gradient (fun x=>U (face j y).1 (x,readBlock j y.2)) y.1=
        gradient (fun x=>Real.log ((f (x,y.2)/B (face j y).1)/
          (density P r (x+t • R.adjoint y.2)*stdDensity (readBlock j y.2)))) y.1 := by
  intro A R f₁ f κ₁ κ V B₁ B J A₀ U
  let ν : Measure (State d n) := (Γ₁.map (split j)).fst
  let : IsProbabilityMeasure ν := rf.retainedProb
  obtain ⟨C₁,b₁,hC₁,hb₁,hEnv₁⟩ := rf.unitUpper
  obtain ⟨C₂,b₂,hC₂,hb₂,hEnv₂⟩ := rf.fullUpper
  have hUnit : (densityLaw (vol d n) f₁).map (split j)=ν ⊗ₘ κ₁ := by
    change (densityLaw (vol d n) rf.unitDensity).map (split j)=ν ⊗ₘ κ₁
    rw [←rf.unitLaw]
    exact rf.unitSplit
  have hHigh : (densityLaw (vol d n) f).map (split j)=ν ⊗ₘ observe κ₁ β := by
    change (densityLaw (vol d n) rf.fullDensity).map (split j)=ν ⊗ₘ observe κ₁ β
    rw [←rf.fullLaw]
    exact rf.fullSplit
  have hUp := V0808InitialHeldFromUnitAndHigh.actual_from_two_splits P hr i j hij t hβ
    f₁ f rf.unitSmooth.continuous rf.fullSmooth.continuous rf.unitPos rf.fullPos
    hC₁ hC₂ hb₁ hb₂ hEnv₁ hEnv₂ ν hUnit hHigh
  rw [rf.fullLaw]
  exact hUp

end
end ColdStartV13.V0808InitialHeldScheduledUpper

#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledUpper.native_gradient
#print axioms ColdStartV13.V0808InitialHeldScheduledUpper.native_gradient
