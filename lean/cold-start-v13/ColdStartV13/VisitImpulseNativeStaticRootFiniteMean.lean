import ColdStartV13.VisitImpulseNativeStaticSpareRead
import ColdStartV13.VisitImpulseNativeRootScalar
import ColdStartV13.VisitImpulseNativeStaticInitialRead
import ColdStartV13.VisitImpulseNativeStaticDefectSplit

namespace ColdStartV13.VisitImpulseNativeStaticRootFiniteMean
open ColdStartV13.VisitNativeTraceRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitImpulseNativeStaticRootPack ColdStartV13.VisitImpulseNativeRootScalar
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeStaticDefectSplit
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.InitialBlockCoordinates
open ColdStartV13.FisherHeatPointwise
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Exact equality of the original unit root logarithm used in the
static proof and the signed initial j on the same native finite-p
raw law; this identity does not depend on an arbitrary tree chart. -/
theorem actual (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time : ℕ)
    (g₁ g₂ w : ℝ) (hw : 10≤w) :
    let F := C.frame
    let H := h+1
    let nw := Wn C.p h
    let n := (paddedRows C.p H nw g₁ g₂).length
    let eqn : n+1=M C.p h := congrArg (·+1) (paddedRows_length C.p H nw g₁ g₂)
    let ζ : Fin n→ℝ := fun _=>1
    let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ)
    let μw := rawLaw F h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ w
    let J := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    (∫ z,rootDefect F (ref C) J z ∂μ₁)=
      ∫ y,j (ref C) R (chartT F C.p1 R) (1/2) y ∂μw := by
  intro F H nw n eqn ζ μ₁ μw J R
  let f := rootDefect F (ref C) J
  let Z := (ContinuousLinearMap.fst ℝ X (ArraySpace (M C.p h) d)).prod
    (J.adjoint.comp (ContinuousLinearMap.snd ℝ X (ArraySpace (M C.p h) d)))
  have hf : Measurable f := by
    rw [show f=test C ∘ Z from funext (fun z=>(identify C (Z z)).symm)]
    exact (VisitImpulseNativeRootScalar.measurable C).comp Z.continuous.measurable
  have hsp : ∀ z v,f (z+atom (Fin.last (physicalCount C.p h+nw)) v)=f z := by
    intro z v
    exact root_spare (p:=C.p) (h:=h)
      (fun z : X×X=>defect F z.1 z.2+(logDensity (ref C) 1 z.1-
        logDensity (ref C) (1-(1/2:ℝ)^2) (z.1+(1/2:ℝ) • initialBlock F z))) z v
  have hEq : (∫ z,f z ∂μ₁)=∫ z,f z ∂reindex eqn μw :=
    VisitImpulseNativeStaticSpareRead.actual F C.p1 ξ history jstep time g₁ g₂ w hw f hf hsp
  exact hEq.trans
    (VisitImpulseNativeStaticInitialRead.actual C ξ history jstep time g₁ g₂ w f (fun _=>rfl))

end
end ColdStartV13.VisitImpulseNativeStaticRootFiniteMean
#print axioms ColdStartV13.VisitImpulseNativeStaticRootFiniteMean.actual
