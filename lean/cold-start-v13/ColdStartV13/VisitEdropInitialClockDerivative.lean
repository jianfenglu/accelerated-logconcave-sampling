import ColdStartV13.VisitEdropInitialSignedSetup
import ColdStartV13.VisitInitialSignedActualPair
import ColdStartV13.VisitGainTimePairRawDensity
import ColdStartV13.VisitEdropSharedFejerClock
import ColdStartV13.VisitInitialEntropySignedWitnessCompare

/-! The actual half-clock finite-precision C* pairing with the identical
native posterior and moving reference. Its derivative is the very
Eulerian tested density expression used by the original paid signed Q.
No claim is made about the numerical decomposition of that derivative. -/
namespace ColdStartV13.VisitEdropInitialClockDerivative
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitEdropInitialSignedSetup ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialEntropySignedWitnessCompare (signedQ)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitInitialReferencePDE (rdens initVel)
open ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitFiniteSparePair
open ColdStartV13.FisherHeatPointwise ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.RelativeDeBruijn
open scoped RealInnerProductSpace Topology
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def source (q : Setup d h) (ζ : Fin q.n→ℝ) : Measure q.M :=
  rawLaw q.C.frame q.depth q.ξ q.history q.jstep (h+1) q.nw q.time
    q.g₁ q.g₂ (paths q.C.p h) ζ q.w

def column (q : Setup d h) (ζ : Fin q.n→ℝ) : Fin (q.n+1)→ℝ :=
  observedColumn (spareCompletion (reduced q.a ζ)) (Fin.last q.n) (precisionGain q.w)

def chartLog (q : Setup d h) (ζ : Fin q.n→ℝ) (k : Joint X→ℝ)
    (e : ℝ→q.M≃q.M) (z : ℝ×q.M) : ℝ :=
  Real.log (obs (e z.1) (raw k (column q ζ)) z.2)-Real.log (rdens q.ref q.root z.1 z.2)

def pair (q : Setup d h) (ζ : Fin q.n→ℝ) (k : Joint X→ℝ) (e : ℝ→q.M≃q.M) (r : ℝ) : ℝ :=
  let L := slice (chartLog q ζ k e) r
  let α := VisitFiniteSparePair.coeff q.a ζ q.w
  ∫ y,inner ℝ (VisitFiniteSparePair.U L y) (Z L α y) ∂(source q ζ).map (fun y=>q.chart (r,y))

def rate (q : Setup d h) (ζ : Fin q.n→ℝ) (k : Joint X→ℝ) (e : ℝ→q.M≃q.M) (r : ℝ) : ℝ :=
  let L := slice (chartLog q ζ k e) r
  let B := initVel (logDensity q.ref (1-r^2)) q.root r
  let V := fun y=>adv q.chart (e r) r y-B y
  let α := VisitFiniteSparePair.coeff q.a ζ q.w
  ∫ y,∑ i : Fin d,post (rdens q.ref q.root r) L B V
    (Xdir q.n i) 0 (α • Sdir q.n i) 0 y ∂(source q ζ).map (fun y=>q.chart (r,y))

theorem actual (q : Setup d h) (hξ : 0<q.ξ) (hw : 10≤q.w)
    (ζ : Fin q.n→ℝ) (hζ₀ : ∀j,0≤ζ j) (hζ₁ : ∀j,ζ j≤1) :
    ∃ (k : Joint X→ℝ) (e : ℝ→q.M≃q.M), ContDiff ℝ 2 k ∧ (∀y,0<k y) ∧ q.good k ∧
      (∀t∈Ioo (0:ℝ) (1/2),∀y,e t y=q.chart (t,y)) ∧
      (∀t∈Ioo (0:ℝ) (1/2),HasDerivAt (pair q ζ k e) (rate q ζ k e t) t) := by
  have hA : 90≤q.C.A := by have := q.C.hA; omega
  obtain ⟨e,f,hf,hμ,he,hD,_⟩ :=
    VisitInitialSignedActualPair.actual hA q.C.k16 rfl q.C.cut
      q.C.hk q.C.hsc q.C.hU q.C.hlip q.C.x₀ q.C.hmode q.depth hξ q.history q.jstep
      (h+1) q.nw q.time q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h) ζ hζ₀ hζ₁ hw
  obtain ⟨k,hk,hP,hK,_hRaw,hUnique⟩ :=
    VisitGainTimePairRawDensity.actual q.C.frame q.depth hξ q.history q.jstep (h+1) q.nw
      q.time q.C.p1 q.g₁ q.g₂ (paths q.C.p h) (paths_inj q.C.p h) ζ hζ₀ hζ₁ hw
  have hf' : f=raw k (column q ζ) := hUnique f hμ hf
  rw [hf'] at hD
  exact ⟨k,e,hk,hP,hK,he,hD⟩

/-- The signed native inner clock uses the derivative of that very
C* at interior times, with the exact shared Fejér discrepancy. -/
theorem clock (q : Setup d h) (ζ : Fin q.n→ℝ)
    (k : Joint X→ℝ) (e : ℝ→q.M≃q.M)
    (hD : ∀t∈Ioo (0:ℝ) (1/2),HasDerivAt (pair q ζ k e) (rate q ζ k e t) t) :
    signedQ q.C.p (source q ζ) q.ref q.root q.chart
      (VisitFiniteSparePair.coeff q.a ζ q.w) q.length (column q ζ) k e=
      q.length*(∫ t in (0:ℝ)..(1/2),
        VisitPathComparisonScalar.massMismatch (VisitActualFejerDiscrepancy.ν (VisitController.gridN q.C.p)) t*
          deriv (pair q ζ k e) t) := by
  unfold signedQ
  change q.length*(∫ t in (0:ℝ)..(1/2),(initialCDF q.C.p t-t)*rate q ζ k e t)=_
  apply congrArg (fun r : ℝ=>q.length*r)
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)
  intro t ht
  change (initialCDF q.C.p t-t)*rate q ζ k e t =
    VisitPathComparisonScalar.massMismatch (VisitActualFejerDiscrepancy.ν (VisitController.gridN q.C.p)) t*
      deriv (pair q ζ k e) t
  rw [VisitEdropSharedFejerClock.coefficient q.C.p1 t,(hD t ht).deriv]

end
end ColdStartV13.VisitEdropInitialClockDerivative
#print axioms ColdStartV13.VisitEdropInitialClockDerivative.actual
#print axioms ColdStartV13.VisitEdropInitialClockDerivative.clock
