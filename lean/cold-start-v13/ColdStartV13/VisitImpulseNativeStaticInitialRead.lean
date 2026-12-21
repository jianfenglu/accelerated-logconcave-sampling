import ColdStartV13.VisitImpulseNativeRootStaticGauge

namespace ColdStartV13.VisitImpulseNativeStaticInitialRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareAttenuation
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.InitialBlockCoordinates
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.FisherHeatPointwise ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitInitialPhysicalCotangent
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

private def castState {n m : ℕ} (he : n=m) (z : State d n) : State d m := he ▸ z

private theorem cast_fst {n m : ℕ} (he : n=m) (z : State d n) :
    (castState he z).1=z.1 := by subst m; rfl

private theorem cast_root {n m : ℕ} (he : n=m) (i : Fin n) (z : State d n) :
    (lift (d:=d) (basis (i.cast he))).adjoint (castState he z).2=
      (lift (d:=d) (basis i)).adjoint z.2 := by
  subst m
  rfl

private theorem integral_cast {n m : ℕ} (he : n=m) (μ : Measure (State d n))
    (J : State d m→ℝ) : (∫ z,J z ∂reindex he μ)=∫ z,J (castState he z) ∂μ := by
  subst m
  rfl

/-- The root term of the native static entropy inequality is exactly
the original signed initial clock endpoint on the same padded rawLaw.
Only the dependent array index and its original slot zero are cast. -/
theorem actual (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ w : ℝ)
    (jRoot : State d (M C.p h)→ℝ) :
    let H := h+1
    let nw := Wn C.p h
    let n := (paddedRows C.p H nw g₁ g₂).length
    let heq : n+1=M C.p h := congrArg (·+1) (paddedRows_length C.p H nw g₁ g₂)
    let P := gibbs (scaledPotential C.U C.a)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let J := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
    let ζ : Fin n→ℝ := fun _=>1
    let μ := rawLaw C.frame h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ w
    (∀ z,jRoot z=defect C.frame z.1 (J.adjoint z.2)+
      (logDensity P 1 z.1-logDensity P (1-(1/2:ℝ)^2)
        (z.1+(1/2:ℝ) • initialBlock C.frame (z.1,J.adjoint z.2)))) →
    (∫ z,jRoot z ∂reindex heq μ)=∫ y,j P R (chartT C.frame C.p1 R) (1/2) y ∂μ := by
  intro H nw n heq P R J ζ μ hRoot
  rw [integral_cast]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have he : (0:Fin (n+1)).cast heq=slot (p:=C.p) (h:=h) none := Fin.ext rfl
  have hZ : J.adjoint (castState heq y).2=R.adjoint y.2 := by
    change (lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))).adjoint (castState heq y).2=_
    rw [←he]
    exact cast_root heq 0 y
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  change jRoot (castState heq y)=_
  rw [hRoot (castState heq y),cast_fst heq y,hZ]
  exact (VisitImpulseNativeRootStaticGauge.actual C R hR y).symm

end
end ColdStartV13.VisitImpulseNativeStaticInitialRead
#print axioms ColdStartV13.VisitImpulseNativeStaticInitialRead.actual
