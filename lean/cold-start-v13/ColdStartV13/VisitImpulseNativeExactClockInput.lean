import ColdStartV13.VisitImpulseNativeExactProjection
import ColdStartV13.ClockScheduledHstarPrice

/-! The literal deterministic impulse law. This definition alone does not use
the entropy bound at positive precision or its endpoint log-integral proofs. -/
namespace ColdStartV13.VisitImpulseNativeExactClockTerms
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation ColdStartV13.ComparisonTableTree
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size
/-- The explicit deterministic physical Φ⁰ and root B_c/shear, followed
by the original Q and position read. The type-level compact embedding
changes no data, sampler state, or Gaussian spectator. -/
def impulseLaw (C : Data d) (h : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) : Measure (X×X) :=
  let F := C.frame
  let p := C.p
  let m := M p h
  let nw := Wn p h
  let H := h+1
  let n := (paddedRows p H nw g₁ g₂).length
  let ζ : Fin n→ℝ := fun _=>1
  let eqn : n+1=m := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
  let e₀ := spareCompletion (reduced (paddedCoeff p H nw g₁ g₂) ζ)
  let e := fun j : Fin m=>e₀ (j.cast eqn.symm)
  let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
  let Q := lift (d:=d) e
  let b := (1/2:ℝ)*sampleLength (1/16) g₁ g₂
  let Φ := VisitImpulseNativeExactHead.formula F J ∘
    VisitImpulseNativeExactLocal.formula (h:=h) F g₁ g₂
  let observe := fun z : State d m=>(z.1+b • Q.adjoint z.2-(1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)
  (μ₁.map Φ).map observe

end
end ColdStartV13.VisitImpulseNativeExactClockTerms
