import ColdStartV13.V0903OriginalSeedChart
import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.OuterTableColumns
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.KineticLengthHistoryLaw

namespace ColdStartV13.V0903SeedOriginalFullMean
open MeasureTheory ProbabilityTheory Set Real
open VisitArrayConditioning (Space)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitTerminalFullArrayPack (native)
open VisitTerminalAllNodeTape (B)
open VisitSubarrayCoordinates (spareCompletion)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open V0903TimeOriginalFamily (fill)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalPaddedFrame (ldir)
open VisitTerminalCalibratedDirect (hi)
open V0903QuantitativeSignedRead (signed)
open OuterTableColumns (bracketMeasure)
noncomputable section
/-- The literal scalar subterms are definitionally the production
V0903QuantitativeTerminalMeans.full row, not a newly resampled output. -/
theorem actual {d p h:ℕ}(hp:1≤p)(E:B p h d≃B p h d)(de:ContDiff ℝ 3 E)(di:ContDiff ℝ 3 E.symm)
    (ζ:Reduction p (h+1)){s:ℝ}(hs:s∈Icc 0 (1/16:ℝ))(L:ℝ)(J:Space d→ℝ):
    let η:=physicalCoeffs ζ s
    let μ:=(fill (PhysicalLengthReplay.seedLaw d) (spareCompletion η)).map (native E)
    let f:=obs (native E) (raw (fun _:VisitJointPhaseWhite.Joint (Space d)=>1) (spareCompletion η))
    let m:=VisitActualTraceSlots.physicalCount p h+VisitStackAuxiliaryFullLabels.size p h
    let Y:=fun z:State d (m+1)=>z.1
    let T:=fun z:State d (m+1)=>fun i:Fin m=>peek i.castSucc z
    let X₀:=peek (d:=d) (Fin.last m)
    (∫u,signed (μ.prod (stdGaussian (Space d))) (hi Y T X₀ η u)
      ((position f J) ∘ Prod.fst) ((momentum f (ldir η)) ∘ Prod.fst) ∂bracketMeasure L)=0:=by
  intro η μ f m Y T X₀
  have mzero:momentum f (ldir η)=0:=(V0903OriginalSeedChart.actual hp E de di ζ hs).2
  have vanish (u:ℝ):signed (μ.prod (stdGaussian (Space d))) (hi Y T X₀ η u)
      ((position f J) ∘ Prod.fst) ((momentum f (ldir η)) ∘ Prod.fst)=0:=
    V0903OriginalSeedZero.signed_spare_zero μ _ _ f η mzero
  simp only [vanish,integral_zero]
/-- On the actual scalar length measure every supported point lies in the above native interval. -/
theorem integrated {A:ℝ→ℝ}(hz:∀s∈Icc (0:ℝ) (1/16), A s=0):
    Integrable A KineticLengthHistoryLaw.lengthScalarLaw ∧
      (∫s,A s ∂KineticLengthHistoryLaw.lengthScalarLaw)=0:=by
  have hm : Measurable (fun z : ℝ×ℝ => VisitOuterArithmetic.sampleLength (1/16) z.1 z.2) := by
    unfold VisitOuterArithmetic.sampleLength;fun_prop
  have hb:∀ᵐ s ∂KineticLengthHistoryLaw.lengthScalarLaw,s∈Ico (1/32:ℝ) (1/16):=
    (ae_map_iff hm.aemeasurable measurableSet_Ico).mpr (Filter.Eventually.of_forall
      fun z=>KineticSourceClockSelector.sampleLength_mem_Ico z.1 z.2)
  have h:A=ᵐ[KineticLengthHistoryLaw.lengthScalarLaw] (fun _=>0):=
    hb.mono (fun s hs=>hz s ⟨(by norm_num : (0:ℝ)≤1/32).trans hs.1,hs.2.le⟩)
  exact ⟨(integrable_zero _ _ _).congr h.symm,(integral_congr_ae h).trans (integral_zero _ _)⟩
end
end ColdStartV13.V0903SeedOriginalFullMean
#assert_standard_axioms ColdStartV13.V0903SeedOriginalFullMean.actual
#assert_standard_axioms ColdStartV13.V0903SeedOriginalFullMean.integrated
#print axioms ColdStartV13.V0903SeedOriginalFullMean.actual
