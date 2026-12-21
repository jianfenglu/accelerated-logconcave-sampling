import ColdStartV13.VisitEdropNativeReadDef
import ColdStartV13.VisitEdropActualImpulseTelescope
import ColdStartV13.VisitEdropOriginalPairPack
import ColdStartV13.VisitEdropSameBankForce

namespace ColdStartV13.VisitEdropActualPreNoisePoint
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitEdropActualNoiseColumn ColdStartV13.VisitEdropOriginalPairPack
open ColdStartV13.VisitEdropSameBankForce
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead
open ColdStartV13.ComparisonMomentStep ColdStartV13.VisitEdropImpulseHeadRead
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)
local notation "I" => Input p (h+1) d

/-- Original Φ⁰ and raw entropy observation equal the already defined
literal canonical pre-noise kernel map on the same original input.
No auxiliary probability replacement has yet been used. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (g₁ g₂ : ℝ) (a : I) :
    nativeRead F g₁ g₂ (compiled g₁ g₂ a)=
      beforeNoise ((1/2)*sampleLength (1/16) g₁ g₂) (frozenImpulse F h g₁ g₂) a := by
  let z := compiled g₁ g₂ a
  let s := sampleLength (1/16) g₁ g₂
  let i := slot (p:=p) (h:=h) none
  let J := lift (d:=d) (basis i)
  let Q := lift (d:=d) (nativeAxis p h g₁ g₂)
  let u := VisitImpulseNativeExactHead.formula F J (VisitImpulseNativeExactLocal.formula F g₁ g₂ z)
  let b := draw g₁ g₂ (pack p h d z)
  obtain ⟨hX,hP,hBank⟩ := VisitEdropOriginalPairPack.actual hp g₁ g₂ a
  have hSource : source g₁ g₂ b=source g₁ g₂ a := (realized g₁ g₂ _).trans hBank
  have hZ : J.adjoint z.2=comparisonZ g₁ g₂ a := by
    have hh := congrArg (fun x : B p h d=>x.1.2) hBank
    change peek i z=comparisonZ g₁ g₂ a at hh
    rw [←hh]
    ext k
    change (lift (basis i)).adjoint z.2 k=(readBlock i z.2) k
    rw [basis_adjoint,readBlock_apply]
  have hB_X : b.1.1=a.1.1 := congrArg (fun x : B p h d=>x.1.1) hSource
  have hB_Z : comparisonZ g₁ g₂ b=comparisonZ g₁ g₂ a :=
    congrArg (fun x : B p h d=>x.1.2) hSource
  have hf : readForce F h a.1.1 (comparisonZ g₁ g₂ a) (fun j=>comparisonW j b)
      (fun j=>comparisonG g₁ g₂ j b) =
      readForce F h a.1.1 (comparisonZ g₁ g₂ a) (fun j=>comparisonW j a)
        (fun j=>comparisonG g₁ g₂ j a) := by
    calc
      _ = readForce F h b.1.1 (comparisonZ g₁ g₂ b) (fun j=>comparisonW j b)
          (fun j=>comparisonG g₁ g₂ j b) := by rw [hB_X,hB_Z]
      _ = _ := frontier_force F g₁ g₂ b a hSource
  have hW' := VisitEdropActualImpulseTelescope.actual F hp g₁ g₂ z
  dsimp only at hW'
  rw [same_axis (p:=p) (h:=h) g₁ g₂] at hW'
  change Q.adjoint u.2 =
    impulse F h (s/2) z.1 (Q.adjoint z.2) (J.adjoint z.2)
      (fun path=>comparisonW path b) (fun path=>comparisonG g₁ g₂ path b) at hW'
  have hW : Q.adjoint u.2=frozenImpulse F h g₁ g₂ a := by
    rw [hW',hX,hP,hZ]
    unfold frozenImpulse ComparisonTableRead.impulse
    rw [hf,show s/2=(1/2)*sampleLength (1/16) g₁ g₂ by unfold s; ring]
  change (u.1+(s/2) • Q.adjoint u.2-(1/2:ℝ) • J.adjoint u.2,Q.adjoint u.2)=_
  rw [VisitEdropImpulseHeadRead.actual F g₁ g₂ (s/2) z Q,hX,hW]
  unfold beforeNoise
  rw [show s/2=(1/2)*sampleLength (1/16) g₁ g₂ by unfold s; ring]

end
end ColdStartV13.VisitEdropActualPreNoisePoint
#print axioms ColdStartV13.VisitEdropActualPreNoisePoint.actual
