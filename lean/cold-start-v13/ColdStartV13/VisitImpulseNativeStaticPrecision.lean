import ColdStartV13.VisitImpulseNativePhaseDefectPrecision
import ColdStartV13.VisitImpulseActualStaticConsumer

namespace ColdStartV13.VisitImpulseNativeStaticPrecision
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitImpulseSourceEntropy ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
noncomputable section

variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def castState {n m : ℕ} (h : n=m) (z : State d n) : State d m := h ▸ z

theorem castState_cont {n m : ℕ} (h : n=m) : Continuous (castState (d:=d) h) := by
  subst m
  exact continuous_id

theorem integral_reindex {n m : ℕ} (h : n=m) (μ : Measure (State d n))
    (D : State d m→ℝ) :
    (∫ z,D z ∂reindex h μ)=∫ z,D (castState h z) ∂μ := by
  subst m
  rfl

theorem cast_spare {n m : ℕ} (h : n=m) (z : State d (n+1)) (v : X) :
    castState (congrArg (·+1) h) (z+atom (Fin.last n) v) =
      castState (congrArg (·+1) h) z+atom (Fin.last m) v := by
  subst m
  rfl

/-- The original static entropy defect reads on the **same** finite
precision full compact source.  The only type normalization is the
literal padded-row count, and the old spare is identified under it. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) (D : State d (M p h)→ℝ) (hM : Measurable D)
    (hD : ∀ z v,D (z+atom (Fin.last (physicalCount p h+Wn p h)) v)=D z)
    {w : ℝ} (hw : 10≤w) :
    let H := h+1
    let nw := Wn p h
    let n := (paddedRows p H nw g₁ g₂).length
    let eqn : n+1=M p h := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let ζ : Fin n→ℝ := fun _=>1
    let B := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ (paths p h))
    let η := reduced (paddedCoeff p H nw g₁ g₂) ζ
    let e := spareCompletion η
    let a := spareGain e (Fin.last n) (precisionGain w)
    let P := phaseLaw F h ξ history (jstep+1)
    let τ := baseMeasure d
    let μ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
    let Z := (P.prod (τ.prod (stdGaussian X))).map
      (fun z : (X×X)×(Realization d×X) =>
        (z.1.1,attenuateSample (lift e) (lift (basis (Fin.last n))) a
          (Real.sqrt (1-a^2)) z.1.2 (B z.2.1,z.2.2)))
    (∫ z,D z ∂μ)=∫ z,D z ∂reindex eqn Z := by
  intro H nw n eqn ζ B η e a P τ μ Z
  let D₀ := D ∘ castState (d:=d) eqn
  have hD₀ : Measurable D₀ := hM.comp (castState_cont eqn).measurable
  have hS : ∀ z v,D₀ (z+atom (Fin.last n) v)=D₀ z := by
    intro z v
    change D (castState eqn (z+atom (Fin.last n) v))=D (castState eqn z)
    have hc := cast_spare (d:=d) (paddedRows_length p H nw g₁ g₂) z v
    change castState eqn (z+atom (Fin.last n) v)=
      castState eqn z+atom (Fin.last (physicalCount p h+nw)) v at hc
    rw [hc,hD]
  have hη : ∑ i,(η i)^2≤1/128 :=
    (reduced_mass (paddedCoeff p H nw g₁ g₂) ζ (fun _=>by norm_num [ζ])
      (fun _=>by norm_num [ζ])).trans (paddedCoeff_mass p H nw hp g₁ g₂)
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
  have hE := VisitImpulseNativePhaseDefectPrecision.actual B (taggedArray_measurable _) η hη
    P τ D₀ hD₀ hS hw
  rw [show μ = reindex eqn (liftInput P τ B (lift e)) from rfl,
    integral_reindex,integral_reindex]
  exact hE

end
end ColdStartV13.VisitImpulseNativeStaticPrecision
#print axioms ColdStartV13.VisitImpulseNativeStaticPrecision.actual
