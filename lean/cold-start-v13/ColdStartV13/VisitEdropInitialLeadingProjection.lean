import ColdStartV13.VisitEdropInitialSignedSetupCore
import ColdStartV13.VisitEdropInitialActualGeometry
import ColdStartV13.VisitEdropInitialCompactRawMean

namespace ColdStartV13.VisitEdropInitialSignedSetup.Setup
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitSparePhysical ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitActualCurvePositive
open ColdStartV13.VisitEdropInitialCompactRawMean
open scoped RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem root_read (q : Setup d h) (y : q.M) :
    q.root.adjoint y.2=readBlock (0:Fin (q.n+1)) y.2 := by
  ext i
  change (lift (basis (0:Fin (q.n+1)))).adjoint y.2 i=(readBlock (0:Fin (q.n+1)) y.2) i
  rw [basis_adjoint]
  rfl

theorem force_eq_compact (q : Setup d h) (k : Joint X→ℝ) :
    q.force k=fun t=>∫ y,rawForce q.C.frame k q.w q.b t y ∂q.law := by
  funext t
  apply integral_congr_ae
  filter_upwards with y
  change inner ℝ (rawZ k q.w q.b₀ y) (Fout q.C.frame t y.1 (q.root.adjoint y.2))=
    rawForce q.C.frame k q.w q.b t y
  simp only [q.same_column,q.root_read y,rawForce]

theorem trace_eq_compact (q : Setup d h) :
    q.trace=fun t=>∫ y,rawTrace q.C.frame q.phase q.w q.b t y ∂q.law := by
  funext t
  apply integral_congr_ae
  filter_upwards with y
  change VisitInitialPhysicalPrefix.contraction (sourceQ q.phase q.w (rawRead q.b₀ y)) (canonicalRootK
      (fderiv ℝ (B q.C.frame t y.1) (q.root.adjoint y.2)-1)
      (fderiv ℝ (fun x=>B q.C.frame t x (q.root.adjoint y.2)) y.1))=rawTrace q.C.frame q.phase q.w q.b t y
  simp only [q.same_column,q.root_read y,rawTrace]

theorem leading_compact (q : Setup d h) (hξ : 0<q.ξ) (hw : 10≤q.w)
    (k : Joint X→ℝ) (hZ : q.canonical k) :
    q.leading k=VisitEdropInitialCompactSigned.value (h:=h) q.C.frame q.phase (q.length,q.w) := by
  have hLaw : q.law.map (rawRead₀ q.b)=VisitEdropInitialCompactPhase.push (p:=q.C.p) (h:=h)
      q.phase q.length q.w :=
    VisitEdropInitialCompactPhase.actual (h:=h) q.C q.depth hξ q.history q.jstep q.time q.g₁ q.g₂ hw
  obtain ⟨hF,hJ⟩ := VisitEdropInitialActualGeometry.actual q.C
  have h := VisitEdropInitialCompactRawMean.signed (h:=h) q.C.frame q.C.p1 q.phase
    hF hJ q.law q.length q.w hw q.b k hLaw hZ
  unfold leading
  rw [q.force_eq_compact k,q.trace_eq_compact]
  exact h.symm


end
end ColdStartV13.VisitEdropInitialSignedSetup.Setup
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.root_read
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.force_eq_compact
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.trace_eq_compact
#print axioms ColdStartV13.VisitEdropInitialSignedSetup.Setup.leading_compact
