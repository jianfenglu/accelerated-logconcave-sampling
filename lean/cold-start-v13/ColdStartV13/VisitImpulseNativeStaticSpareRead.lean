import ColdStartV13.VisitImpulseNativeStaticPrecision
import ColdStartV13.VisitImpulseNativeStaticNamedRaw

namespace ColdStartV13.VisitImpulseNativeStaticSpareRead
open ColdStartV13.VisitNativeTraceRead
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitImpulseNativeStaticFibreLaw
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitActualTraceSlots
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Finite auxiliary precision changes neither the value nor the
physical sample of any spare-free signed test on the original tree.
The output uses the canonical rawLaw name of the clock proofs. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ w : ℝ) (hw : 10≤w)
    (f : State d (M p h)→ℝ) (hf : Measurable f)
    (hs : ∀ z v,f (z+atom (Fin.last (physicalCount p h+Wn p h)) v)=f z) :
    let nw := Wn p h
    let H := h+1
    let n := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := fun _=>1
    let eqn : n+1=M p h := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
    let μw := reindex eqn (rawLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w)
    (∫ z,f z ∂μ₁)=∫ z,f z ∂μw := by
  intro nw H n ζ eqn μ₁ μw
  let η := reduced (paddedCoeff p H nw g₁ g₂) ζ
  let t := spareCompletion η
  let g := spareGain t (Fin.last n) (precisionGain w)
  let Λ := phaseLaw F h ξ history (jstep+1)
  let τ := (baseMeasure d).prod (stdGaussian X)
  let G := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ (paths p h))
  let D : (X×X)×(Realization d×X)→State d (n+1) := fun z=>
    (z.1.1,attenuateSample (lift t) (lift (basis (Fin.last n))) g
      (Real.sqrt (1-g^2)) z.1.2 (G z.2.1,z.2.2))
  have hLaw : rawLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w=
      (Λ.prod τ).map D :=
    VisitImpulseNativeStaticNamedRaw.actual F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w
  have he : (∫ z,f z ∂μ₁)=∫ z,f z ∂reindex eqn ((Λ.prod τ).map D) :=
    VisitImpulseNativeStaticPrecision.actual F hp ξ history jstep time g₁ g₂ f hf hs hw
  exact he.trans (congrArg (fun μ=>∫ z,f z ∂reindex eqn μ) hLaw.symm)

end
end ColdStartV13.VisitImpulseNativeStaticSpareRead
#print axioms ColdStartV13.VisitImpulseNativeStaticSpareRead.actual
