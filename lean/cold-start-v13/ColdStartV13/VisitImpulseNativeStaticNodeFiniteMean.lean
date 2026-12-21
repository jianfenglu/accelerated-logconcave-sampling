import ColdStartV13.VisitImpulseNativeStaticSpareRead
import ColdStartV13.VisitImpulseNativeStaticSignedPhase
import ColdStartV13.VisitImpulseNativeEntropyClockTerms

namespace ColdStartV13.VisitImpulseNativeStaticNodeFiniteMean
open ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitRetainedArrayBayes
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeStaticPhaseLog
open ColdStartV13.VisitImpulseNativeEntropyClockTerms ColdStartV13.VisitImpulseNativeStaticFibreLaw
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGaussianSupply
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

private theorem uncast {m n : ℕ} (h : m=n) (μ : Measure (State d (m+1))) :
    reindex (congrArg (·+1) h) μ=
      μ.map (Prod.map id (castArray (d:=d) (congrArg (·+1) h))) := by
  subst n
  have hi : (Prod.map id (castArray (d:=d) (rfl : m+1=m+1))) =
      (id : State d (m+1)→State d (m+1)) := by
    funext z
    cases z
    rfl
  rw [hi,Measure.map_id]
  rfl

/-- Each literal original local log defect is a native conditional
clock mean at every auxiliary precision on the very same draw.
No chart equivalence is existentially reselected here. -/
theorem actual (C : Data d) (hH : h+1=C.H) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ p : ℝ) (hp : 10≤p)
    (u : N C.p h) :
    let F := C.frame
    let nw := Wn C.p h
    let H := h+1
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := fun _=>1
    let eqn : n+1=M C.p h := congrArg (·+1) (paddedRows_length C.p H nw g₁ g₂)
    let Λ := phaseLaw F h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
    let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ)
    let β := precisionGain p
    let v := full β (retained C.p C.H (fun _=>⟨1,by norm_num⟩) (sampleLength (1/16) g₁ g₂))
    (∫ z,rawDefect F g₁ g₂ 1 u z ∂μ₁)=
      ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
  intro F nw H n ζ eqn Λ μ₁ β v
  have hΛ := phaseLaw_hasMoment F h ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := hΛ.1
  let f := rawDefect F g₁ g₂ 1 u
  have hA : 90≤C.A := by have := C.hA; omega
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (F.force r) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
      C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 r hr
  have hf : Measurable f := VisitImpulseNativeCompactDefectMeas.actual F g₁ g₂ 1 u hF
  have hS := VisitImpulseNativeStaticDefectSplit.local_spare F g₁ g₂ 1 u
  let μw := rawLaw F h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ p
  have hs : (∫ z,f z ∂μ₁)=∫ z,f z ∂reindex eqn μw :=
    VisitImpulseNativeStaticSpareRead.actual F C.p1 ξ history jstep time g₁ g₂ p hp f hf hS
  have hLaw := VisitImpulseNativeStaticNamedRaw.actual F h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ p
  have hη : reduced (paddedCoeff C.p H nw g₁ g₂) ζ=
      paddedCoeff C.p H nw g₁ g₂ := funext (fun j=>one_mul _)
  dsimp only at hLaw
  simp only [hη] at hLaw
  rw [hs]
  change (∫ z,f z ∂reindex eqn
    (rawLaw F h ξ history jstep H nw time g₁ g₂ (paths C.p h) ζ p))=_
  rw [hLaw,uncast (paddedRows_length C.p H nw g₁ g₂)]
  exact VisitImpulseNativeStaticSignedPhase.actual C hH Λ hΛ.2 time g₁ g₂ hp
    (root C u) (addr C hH u) (t:=1) (by norm_num)

end
end ColdStartV13.VisitImpulseNativeStaticNodeFiniteMean
#print axioms ColdStartV13.VisitImpulseNativeStaticNodeFiniteMean.actual
