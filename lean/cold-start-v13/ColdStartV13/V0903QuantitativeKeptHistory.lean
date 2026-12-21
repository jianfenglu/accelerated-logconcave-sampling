import ColdStartV13.V0903QuantitativeHistoryRealize
import ColdStartV13.V0903TimeUnitEndpoint
import ColdStartV13.V0106RefreshScoresCore

/-! For fixed incoming history the clock's observed sheared measure is
the pre-noise kernel at every fresh supported length. The left hand side
uses the single fixed old phase at every s; it does not vary a past phase
or choose a new source-density version when integrating the clock. -/
namespace ColdStartV13.V0903QuantitativeKeptHistory
open MeasureTheory ProbabilityTheory Real Set
open VisitArrayConditioning (Space)
open VisitStackAuxiliaryFullLabels (slot)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalAllNodeTape (N B)
open VisitTerminalFullArrayPack (native pack)
open VisitNativeTraceRead (peek)
open VisitTerminalRealizeInput (draw)
open VisitTerminalAllVisitChart (zeroGain)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open ClockScheduledHstarPrice (Data)
open V0903TimeOriginalFamily (fill)
open V0903TimePhysicalKL (kept)
open V0903TimeUnitEndpoint (unit)
open V0903PhysicalNextLaw (rootRow)
open VisitObservedPhaseWhite (momentumObservedLaw)
open ComparisonMomentStep (noisyPhase)
open ScheduledComparisonLaw (phaseLaw)
open RandomLengthDisintegration (pastLengths)
open ComparisonEndpointKernels (preNoiseKernel)
noncomputable section
theorem actual {d:ℕ}(D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ)
    (E:B D.p (D.H-1) d≃B D.p (D.H-1) d)
    (row:∀g₁ g₂ x,let z:=draw g₁ g₂ (pack D.p (D.H-1) d x)
      (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
      ∀w:N D.p (D.H-1),(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain z)
    {s:ℝ}(hs:s∈Ico (1/32:ℝ) (1/16))(β:ℝ):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let j:=step+1
    let η:=physicalCoeffs (unit D.p h)
    let i:=rootRow D.p h
    let Λ:=phaseLaw D.frame h ξ hist j
    let μ:=fun t=>(fill Λ (spareCompletion (η t))).map (native E)
    let Q:=preNoiseKernel D.frame h ξ j (pastLengths j hist,s)
    kept μ η i β s=V0106RefreshScores.observed (noisyPhase Q (s/2) 0) β:=by
  intro h ξ j η i Λ μ Q
  obtain ⟨hist',eΛ,es,el,eQ⟩:=V0903QuantitativeHistoryRealize.actual D.frame h ξ hist j hs
  have eq:=V0903TimeUnitEndpoint.actual D hist' step 0 β E (row (hist' j).1 (hist' j).2)
  dsimp only at eq
  change kept (fun t=>(fill (phaseLaw D.frame h ξ hist' j) (spareCompletion (η t))).map (native E))
    η i β (VisitOuterArithmetic.sampleLength (1/16) (hist' j).1 (hist' j).2)=
    momentumObservedLaw (noisyPhase (KineticSourcePhaseClock.actualShiftedPhase D.frame h ξ hist' j)
      (ScheduledComparisonLaw.length (hist' j).1 (hist' j).2) 0) β (sqrt (1-β^2)) at eq
  rw [eΛ,es,el,←eQ] at eq
  exact eq
end
end ColdStartV13.V0903QuantitativeKeptHistory
#assert_standard_axioms ColdStartV13.V0903QuantitativeKeptHistory.actual
