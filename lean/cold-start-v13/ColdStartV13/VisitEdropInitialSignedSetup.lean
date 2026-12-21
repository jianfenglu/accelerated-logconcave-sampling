import ColdStartV13.VisitEdropInitialSignedExact
import ColdStartV13.VisitTerminalAllLabels
import ColdStartV13.VisitActualCurvePositive
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitEdropInitialSignedSetupCore

namespace ColdStartV13.VisitEdropInitialSignedSetup
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitInitialPhysicalFields
open ColdStartV13.VisitActualCurvePositive ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitLiteralTimeVelocity
open scoped RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

namespace Setup

variable (q : Setup d h)

/-- Specialize the already strict original signed exact theorem. The
native likelihood k and chart witness are retained together. -/
theorem witness (hξ : 0<q.ξ) (hp : 10≤q.w) :
    ∃ (e : ℝ→q.M≃q.M) (f : q.M→ℝ) (k : Joint X→ℝ),q.Witness e f k := by
  have hA : 90≤q.C.A := by have := q.C.hA; omega
  have h₀ (j : Fin q.n) : 0≤q.ζ j := zero_le_one
  have h₁ (j : Fin q.n) : q.ζ j≤1 := le_rfl
  obtain ⟨e,f,k,hf,hμ,hRaw,hk,hP,hC,hS⟩ :=
    VisitEdropInitialSignedExact.actual hA q.C.k16 rfl q.C.cut
      q.C.hk q.C.hsc q.C.hU q.C.hlip q.C.x₀ q.C.hmode q.depth hξ q.history q.jstep
      (h+1) q.nw q.time q.g₁ q.g₂ (VisitTerminalAllLabels.paths q.C.p h) (VisitTerminalAllLabels.paths_inj q.C.p h) q.ζ h₀ h₁ rfl hp
  refine ⟨e,f,k,⟨hf,hμ,hRaw,hk,hP,hC,?_⟩⟩
  exact hS

end Setup
end
end ColdStartV13.VisitEdropInitialSignedSetup
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.witness
