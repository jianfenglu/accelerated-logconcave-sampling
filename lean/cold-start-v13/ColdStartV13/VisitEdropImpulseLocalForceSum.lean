import ColdStartV13.VisitEdropImpulseLocalProjection
import ColdStartV13.VisitEdropActualLocalClock

namespace ColdStartV13.VisitEdropImpulseLocalForceSum
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.VisitImpulseNativeExactLocal ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSpareAttenuation ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open scoped BigOperators
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

/-- The original comparison force evaluated on the literal recovered
physical inputs of the ambient native state. -/
def packedForce (F : Frame p q L X) (g₁ g₂ : ℝ) (v : B p h d)
    (i : Clock p) (l : List (Clock p)) : X :=
  let a := draw g₁ g₂ v
  F.physicalForce a.1.1 (comparisonZ g₁ g₂ a)
    (fun j=>comparisonW j a) (fun j=>comparisonG g₁ g₂ j a) i l

/-- On the genuine full finite state, the sum of all projected Φ⁰
local increments is exactly the weighted parent-minus-child force
sum, before applying a quadrature/weight list telescope. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (g₁ g₂ : ℝ) (z : E) :
    let ζ := fun _j : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length=>(1:ℝ)
    let eqn : (paddedRows p (h+1) (size p h) g₁ g₂).length+1=M p h :=
      congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
    let e := fun j : Fin (M p h)=>spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ)
        (j.cast eqn.symm)
    let v := pack p h d z
    let f := packedForce F g₁ g₂ v
    (lift (d:=d) e).adjoint (formula F g₁ g₂ z).2 =
      (lift (d:=d) e).adjoint z.2+
        ∑ w : N p h,e (slot (some (.inr w))) • ((1/2:ℝ) •
          (f w.val.2.1 (rayPath w.val)-
            ForceTree.mean (outputWeight p) (fun j=>f w.val.2.1 (j::rayPath w.val)))) := by
  intro ζ eqn e v f
  have hRow := VisitEdropImpulseLocalProjection.actual F g₁ g₂ z
  change (lift (d:=d) e).adjoint (formula F g₁ g₂ z).2 =
    (lift (d:=d) e).adjoint z.2+∑ w : N p h,e (slot (some (.inr w))) •
      (((core F g₁ g₂ v).2 w).2-(v.2 w).2) at hRow
  rw [hRow]
  apply congrArg (fun a : X=>(lift (d:=d) e).adjoint z.2+a)
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg (fun a : X=>e (slot (some (.inr w))) • a)
  let a := draw g₁ g₂ v
  have hLaw := realized g₁ g₂ v
  have hG : actualG g₁ g₂ w.val a=(v.2 w).2 :=
    congrArg (fun b : B p h d=>(b.2 w).2) hLaw
  have h := VisitEdropActualLocalClock.actual F hp g₁ g₂ w.val a
  change (actualLocalReadout F g₁ g₂ w.val zeroGain a).2-actualG g₁ g₂ w.val a=_
    at h
  rw [hG] at h
  exact h

end
end ColdStartV13.VisitEdropImpulseLocalForceSum
#print axioms ColdStartV13.VisitEdropImpulseLocalForceSum.actual
