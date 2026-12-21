import ColdStartV13.VisitImpulseCompactStaticSource
import ColdStartV13.VisitImpulseCompactLagRead

namespace ColdStartV13.VisitImpulseCompactObservedRaw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitImpulseCompactConditionalSource ColdStartV13.VisitImpulseCompactStaticSource
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitController
open scoped ENNReal
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def castArray {n m : ℕ} (h : n=m) (z : ArraySpace n d) : ArraySpace m d := h ▸ z

theorem cast_source {n m : ℕ} (eqn : n=m) (μ : Measure X) (e : Fin n→ℝ) (β : ℝ) :
    ((sourceRetainedJoint μ (lift e) β).fst).map (castArray eqn)=
      (sourceRetainedJoint μ (lift (fun j=>e (j.cast eqn.symm))) β).fst := by
  subst m
  change ((sourceRetainedJoint μ (lift e) β).fst).map id=
    (sourceRetainedJoint μ (lift e) β).fst
  rw [Measure.map_id]

theorem cast_observed {n m : ℕ} (eqn : n=m) (η : Fin n→ℝ) (β : ℝ) :
    (fun j : Fin (m+1)=>observedColumn (spareCompletion η) (Fin.last n) β
      (j.cast (congrArg (·+1) eqn).symm))=
      observedColumn (spareCompletion (fun j=>η (j.cast eqn.symm))) (Fin.last m) β := by
  subst m
  rfl

/-- The exact original raw finite-p W/Z/G/spare realization at a
fixed physical position is the pushforward of the coefficient-
energy source, with no stochastic replacement. This is the first
comparison used before any entropy or pointwise numeric estimate. -/
theorem actual_keep (hp : 1≤p) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (time : ℕ) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let s := sampleLength (1/16) g₁ g₂
    let β := precisionGain w
    let n := (paddedRows p (h+1) (Wn p h) g₁ g₂).length
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    let K := select (p:=p) (h:=h)
    let v := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    let tags := actualMixedTags (h+1) time g₁ g₂ (paths p h)
    let η := paddedCoeff p (h+1) (Wn p h) g₁ g₂
    let e := spareCompletion η
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let raw := fun u : (X×X)×(Realization d×X)=>
      attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) u.1.1
        (taggedArray tags u.2.1,u.2.2)
    let rawLaw := ((μ.prod (Measure.dirac x)).prod ((baseMeasure d).prod (stdGaussian X))).map raw
    ((sourceRetainedJoint μ (axis β v) β).fst).map (keep K)=
      rawLaw.map (castArray (congrArg (·+1) eqn)) := by
  intro s β n eqn K v tags η e j a Q₁ raw rawLaw
  let b := observedColumn (spareCompletion (fun k=>η (k.cast eqn.symm))) (Fin.last _) β
  have h₁ : ((sourceRetainedJoint μ (axis β v) β).fst).map (keep K)=
      (sourceRetainedJoint μ (lift b) β).fst :=
    VisitImpulseCompactConditionalSource.actual (d:=d) (h:=h) hp μ g₁ g₂ hw
  have h₂ : rawLaw=(sourceRetainedJoint μ (lift (observedColumn e j β)) β).fst := by
    have hh := actual_conditioned μ x (h+1) (Wn p h) time hp g₁ g₂ (paths p h)
      (paths_inj p h) (fun _=>1) (fun _=>by norm_num) (fun _=>by norm_num) hw
    have hη : VisitReducedArrayGainGeometry.reduced (paddedCoeff p (h+1) (Wn p h) g₁ g₂)
        (fun _=>1)=η := by
      funext k
      change (1:ℝ)*η k=η k
      exact one_mul _
    dsimp only at hh
    rw [hη] at hh
    exact hh
  rw [h₁,h₂,cast_source,cast_observed eqn η β]

end
end ColdStartV13.VisitImpulseCompactObservedRaw
#print axioms ColdStartV13.VisitImpulseCompactObservedRaw.cast_source
#print axioms ColdStartV13.VisitImpulseCompactObservedRaw.actual_keep

