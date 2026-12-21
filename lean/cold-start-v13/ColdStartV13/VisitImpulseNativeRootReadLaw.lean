import ColdStartV13.VisitImpulseNativeStaticCompactLaw
import ColdStartV13.VisitImpulseNativeStaticNamedRaw

namespace ColdStartV13.VisitImpulseNativeRootReadLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulseNativeStaticFibreLaw
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitCoefficientPhysicalPath
open scoped ProbabilityTheory
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def read {m : ℕ} (j : Fin m) (z : State d m) : X×X := (z.1,readBlock j z.2)

theorem read_meas {m : ℕ} (j : Fin m) : Measurable (read (d:=d) j) :=
  measurable_fst.prodMk ((readBlock j).continuous.measurable.comp measurable_snd)

private theorem cast_read {m n : ℕ} (h : m=n) (j : Fin m) (z : State d m) :
    read (j.cast h) ((Prod.map id (castArray h)) z)=read j z := by
  subst n
  rfl

/-- The exact original padded raw measure and the physical coefficient
kernel agree on their joint old position and original root Z. The
root is not independently redrawn. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ w : ℝ) (hw : 10≤w) :
    let nw := Wn p h
    let H := h+1
    let n := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := fun _=>1
    let Λ := phaseLaw F h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
    let μ := rawLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let v := full β (retained p H (ones (p:=p) (h:=h)) s)
    μ.map (read (d:=d) 0)=(phase Λ β v).map (read (d:=d) 0) := by
  intro nw H n ζ Λ μ β s v
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
  let eqn : n+1=M p h := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
  let T : State d (n+1)→State d (M p h) := Prod.map id (castArray eqn)
  let U := Prod.map (id : X→X) (keep (d:=d) (select (p:=p) (h:=h)))
  let j := slot (p:=p) (h:=h) none
  let J := read (d:=d) j
  have hT : Measurable T := by
    have hC {m k : ℕ} (he : m=k) : Measurable (castArray (d:=d) he) := by
      subst k
      exact measurable_id
    exact measurable_id.prodMap (hC _)
  have hU : Measurable U := measurable_id.prodMap
    (keep (d:=d) (select (p:=p) (h:=h))).continuous.measurable
  have hJ : Measurable J := read_meas j
  have hJT : J ∘ T=read (d:=d) (0:Fin (n+1)) := by
    funext z
    have h0 : (0:Fin (n+1)).cast eqn=j := Fin.ext rfl
    change read j ((Prod.map id (castArray eqn)) z)=read (0:Fin (n+1)) z
    rw [←h0]
    exact cast_read eqn 0 z
  have hJU : J ∘ U=read (d:=d) (0:Fin (Total p H+1)) := by
    funext z
    exact Prod.ext rfl (read_keep_root z.2)
  have hh := VisitImpulseNativeStaticNamedRaw.actual F h ξ history jstep H nw time g₁ g₂
    (paths p h) ζ w
  have hη : VisitReducedArrayGainGeometry.reduced (paddedCoeff p H nw g₁ g₂) ζ =
      paddedCoeff p H nw g₁ g₂ := funext (fun k=>one_mul _)
  dsimp only at hh
  simp only [hη] at hh
  have hCompact := VisitImpulseNativeStaticCompactLaw.actual (p:=p) (h:=h) Λ hp time g₁ g₂ hw
  have hL : μ.map T=(phase Λ β v).map U := by
    dsimp only at hCompact
    change (rawLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w).map T=_
    exact (congrArg (fun ν=>ν.map T) hh).trans hCompact
  calc
    _ = (μ.map T).map J := by rw [Measure.map_map hJ hT,hJT]
    _ = ((phase Λ β v).map U).map J := congrArg (fun ν=>ν.map J) hL
    _ = _ := by rw [Measure.map_map hJ hU,hJU]

end
end ColdStartV13.VisitImpulseNativeRootReadLaw
#print axioms ColdStartV13.VisitImpulseNativeRootReadLaw.actual
