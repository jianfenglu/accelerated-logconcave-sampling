import ColdStartV13.VisitInitialEntropyMaterialSplit
import ColdStartV13.VisitMeanForcePressureGeometry
import ColdStartV13.VisitTranslatedReferenceHessian
import ColdStartV13.VisitInitialEntropyJointTimeKernel

/-! Exact q=(t,s,X,Z,zβ) readback from the old padded genuine clock.
The physical reference centre and relative velocity are the same
functions already priced by the table; neither is redrawn. -/
namespace ColdStartV13.VisitGainTimeInitialPhysicalReadback
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitTranslatedReferenceHessian (center)
open ColdStartV13.VisitInitialEntropyJointSource (root)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitInitialPhysicalCotangent
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d (n+1)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (e : E≃E)
    (he : ∀y,e y=chartT C.frame C.p1 (lift (d:=d) (basis (0:Fin (n+1)))) (t,y))
    (y : E) :
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let z₀ := readBlock (0:Fin (n+1)) y.2
    let x' := center (t • R.adjoint) (e y)
    x'=y.1+t • root C (t,(y.1,z₀)) ∧
      -fitted C.frame C.p1 t y.1 (R.adjoint y.2)-gradient (logDensity (prior C) (1-t^2)) x'
        =mark C.frame t y.1 z₀ .delta := by
  intro R z₀ x'
  have hA : 90≤C.A := by have := C.hA;omega
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hz : R.adjoint y.2=z₀ := by
    ext j
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 j=(readBlock (0:Fin (n+1)) y.2) j
    rw [basis_adjoint]
    rfl
  have hv : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  constructor
  · unfold x'
    rw [he y]
    change y.1+t • R.adjoint (replaceRow R
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y).2=_
    rw [read_replaceRow R hR,hz]
    exact congrArg (fun a : X=>y.1+t • a) (initial_is_b C.frame C.p1 t y.1 z₀)
  · have hFR := VisitInitialActualForceRead.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip
      C.x₀ C.hmode R hR t hv e he y
    have hGrad : gradient (logDensity (prior C) (1-t^2)) x'=-Fout C.frame t y.1 (R.adjoint y.2) := by
      apply (toDual ℝ X).injective
      ext a
      rw [toDual_gradient,map_neg]
      change fderiv ℝ (logDensity (prior C) (1-t^2)) x' a=
        -inner ℝ (Fout C.frame t y.1 (R.adjoint y.2)) a
      have hh : -fderiv ℝ (logDensity (prior C) (1-t^2)) x' a=
        inner ℝ (Fout C.frame t y.1 (R.adjoint y.2)) a := hFR a
      linarith
    rw [hGrad,hz,VisitInitialEntropyFittedDelta.actual C.frame C.p1 t y.1 z₀]
    abel

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialPhysicalReadback
