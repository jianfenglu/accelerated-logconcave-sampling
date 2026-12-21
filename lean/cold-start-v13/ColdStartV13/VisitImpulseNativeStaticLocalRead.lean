import ColdStartV13.VisitImpulseNativeStaticCompactLaw
import ColdStartV13.VisitImpulseNativeCompactDefectMeas

namespace ColdStartV13.VisitImpulseNativeStaticLocalRead
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulseNativeStaticFibreLaw
open ColdStartV13.VisitImpulseNativePhaseSource
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseCompactClockReads
open scoped ProbabilityTheory
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Exact signed local defect under the same original joint law.
The finite precision compact static observation is transported to
the true padded clock law before expectation, not after a test bound. -/
theorem actual (F : Frame p q L X) (t : ℝ) (v₀ : N p h)
    (hF : ∀ u : ℝ, 0 < u → u ≤ 1 → ContDiff ℝ 1 (F.force u))
    (P : Measure (X×X)) [IsProbabilityMeasure P]
    (hp : 1≤p) (time : ℕ) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let nw := Wn p h
    let H := h+1
    let n := (paddedRows p H nw g₁ g₂).length
    let eqn := paddedRows_length p H nw g₁ g₂
    let η := paddedCoeff p H nw g₁ g₂
    let tags := actualMixedTags H time g₁ g₂ (paths p h)
    let e := spareCompletion η
    let β := precisionGain w
    let j := Fin.last n
    let a := spareGain e j β
    let Q := lift (d:=d) e
    let τ := (baseMeasure d).prod (stdGaussian X)
    let B := fun z : X×(Realization d×X)=>
      attenuateSample Q (lift (basis j)) a (√(1-a^2)) z.1 (taggedArray tags z.2.1,z.2.2)
    let len := sampleLength (1/16) g₁ g₂
    let v := full β (retained p H (ones (p:=p) (h:=h)) len)
    let μ := ((P.prod τ).map (raw B)).map
      (Prod.map id (castArray (congrArg (·+1) eqn)))
    (∫ z,rawDefect F g₁ g₂ t v₀ z ∂μ) =
      ∫ z,paddedDefect F z.1 t v₀ z.2 ∂phase P β v := by
  intro nw H n eqn η tags e β j a Q τ B len v μ
  let U := keep (d:=d) (select (p:=p) (h:=h))
  let J := Prod.map (id : X→X) U
  have hJ : Measurable J := measurable_id.prodMap U.continuous.measurable
  have hD : Measurable (rawDefect F g₁ g₂ t v₀) :=
    VisitImpulseNativeCompactDefectMeas.actual F g₁ g₂ t v₀ hF
  have hμ : μ=(phase P β v).map J :=
    VisitImpulseNativeStaticCompactLaw.actual (d:=d) (h:=h) P hp time g₁ g₂ hw
  rw [hμ,integral_map hJ.aemeasurable hD.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun z=>pointwise F g₁ g₂ z.1 t v₀ z.2))

end
end ColdStartV13.VisitImpulseNativeStaticLocalRead
#print axioms ColdStartV13.VisitImpulseNativeStaticLocalRead.actual
