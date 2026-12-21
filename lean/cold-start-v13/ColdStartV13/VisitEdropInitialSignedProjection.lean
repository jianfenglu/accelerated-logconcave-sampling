import ColdStartV13.VisitEdropInitialSignedWitnessMean
import ColdStartV13.VisitEdropInitialLeadingProjection

namespace ColdStartV13.VisitEdropInitialSignedSetup.Setup
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitSparePhysical ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitActualCurvePositive
open ColdStartV13.VisitInitialEntropySignedWitnessCompare
open ColdStartV13.VisitEdropInitialCompactRawMean
open scoped RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The exact original signed initial clock for every actual witness
becomes the single Borel compact read. No pace or tail premise is added. -/
theorem actual_signedQ (q : Setup d h) (hξ : 0<q.ξ) (hw : 10≤q.w) (k : Joint X→ℝ)
    (hk : ContDiff ℝ 2 k) (hkp : ∀y,0<k y) (hK : q.good k)
    (e : ℝ→q.M≃q.M) (he : ∀t∈IntTime,∀y,e t y=q.chart (t,y)) :
    q.nativeQ k e=VisitEdropInitialCompactSigned.value (h:=h) q.C.frame q.phase (q.length,q.w) := by
  obtain ⟨e',he',hZ,hone⟩ := q.core hξ hw k hk hkp hK
  have hEq : q.nativeQ k e=q.nativeQ k e' :=
    VisitInitialEntropySignedWitnessCompare.same q.C.p q.law q.ref q.root q.chart
      q.coeff q.length q.b k k hk.continuous hk.continuous
      (fun y=>(hkp y).le) (fun y=>(hkp y).le) rfl e e' he he'
  exact hEq.trans (hone.trans (q.leading_compact hξ hw k hZ))

end
end ColdStartV13.VisitEdropInitialSignedSetup.Setup
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.actual_signedQ
