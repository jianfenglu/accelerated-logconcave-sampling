import ColdStartV13.VisitImpulseNativeStaticLocalRead
import ColdStartV13.VisitImpulseNativeStaticClockAddress
import ColdStartV13.VisitImpulseNativeStaticPhaseLog

namespace ColdStartV13.VisitImpulseNativeStaticSignedPhase
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitImpulseCompactPhysicalCoeff ColdStartV13.VisitImpulseCompactObservedRaw
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.VisitImpulseNativeStaticFibreLaw
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeStaticPhaseLog
open ColdStartV13.VisitImpulseNativeStaticClockAddress ColdStartV13.ExponentialSquareMoment
open scoped ProbabilityTheory
noncomputable section

variable {d p h H : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

theorem phase_cast (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hH : h+1=H) (β s : ℝ) :
    let u := full β (retained p H (fun _=>⟨1,by norm_num⟩) s)
    let v := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    (phase Λ β u).map
      (Prod.map id (castArray (congrArg (fun k=>Total p k+1) hH.symm)))=phase Λ β v := by
  subst H
  intro u v
  have he : (Prod.map id (castArray (d:=d) (rfl : Total p (h+1)+1=Total p (h+1)+1))) =
      (id : X×ArraySpace (Total p (h+1)+1) d→X×ArraySpace (Total p (h+1)+1) d) := by
    funext z; cases z; rfl
  calc
    _ = phase Λ β u := by rw [he,Measure.map_id]
    _ = _ := rfl

/-- On the original static finite source a selected full-tree log
defect is exactly its original fixed-length signed clock mean in
the old X conditional law. The density chart is not a new input. -/
theorem actual (C : Data d) (hH : h+1=C.H) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (time : ℕ) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w)
    (i : Root C.p) (a : Prefix C.p C.H) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let nw := Wn C.p h
    let n := (paddedRows C.p (h+1) nw g₁ g₂).length
    let eqn := paddedRows_length C.p (h+1) nw g₁ g₂
    let η := paddedCoeff C.p (h+1) nw g₁ g₂
    let tags := actualMixedTags (h+1) time g₁ g₂ (paths C.p h)
    let e := spareCompletion η
    let β := precisionGain w
    let j := Fin.last n
    let gain := spareGain e j β
    let B := fun z : X×(Realization d×X)=>
      attenuateSample (lift e) (lift (basis j)) gain (√(1-gain^2)) z.1
        (taggedArray tags z.2.1,z.2.2)
    let τ := (baseMeasure d).prod (stdGaussian X)
    let μ := ((Λ.prod τ).map (raw B)).map (Prod.map id (castArray (congrArg (·+1) eqn)))
    let s := sampleLength (1/16) g₁ g₂
    let v := full β (retained C.p C.H (fun _=>⟨1,by norm_num⟩) s)
    let v₀ : N C.p h :=
      ⟨⟨⟨a.1.val,by have := a.1.isLt; omega⟩,i.val,a.2⟩,
        by change a.1.val<h; have := a.1.isLt; omega,i.property⟩
    (∫ z,rawDefect C.frame g₁ g₂ t v₀ z ∂μ)=
      ∫ x,∫ y,logAt C i a t (x,y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
  intro nw n eqn η tags e β j gain B τ μ s v v₀
  have hA : 90≤C.A := by have := C.hA; omega
  have hForce := (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
    C.hU C.hsc C.hlip C.x₀ C.hmode).2.1
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (C.frame.force r) := hForce r hr
  let J : X×ArraySpace (Total C.p C.H+1) d→X×ArraySpace (Total C.p (h+1)+1) d :=
    Prod.map id (castArray (congrArg (fun k=>Total C.p k+1) hH.symm))
  have hJ : Measurable J := by
    have cast_meas {m n : ℕ} (he : m=n) : Measurable (castArray (d:=d) he) := by
      subst n; exact measurable_id
    exact measurable_id.prodMap (cast_meas _)
  let f := fun z : X×ArraySpace (Total C.p (h+1)+1) d=>paddedDefect C.frame z.1 t v₀ z.2
  have hf : Measurable f := VisitImpulseNativeCompactDefectMeas.padded C.frame t v₀ hF
  have h₀ : (∫ z,rawDefect C.frame g₁ g₂ t v₀ z ∂μ) =
      ∫ z,f z ∂(phase Λ β v).map J := by
    change (∫ z,rawDefect C.frame g₁ g₂ t v₀ z ∂μ)=
      ∫ z,f z ∂(phase Λ β v).map
        (Prod.map id (castArray (congrArg (fun k=>Total C.p k+1) hH.symm)))
    rw [phase_cast (p:=C.p) Λ hH β s]
    exact VisitImpulseNativeStaticLocalRead.actual C.frame t v₀ hF Λ C.p1 time g₁ g₂ hw
  rw [h₀,integral_map hJ.aemeasurable hf.aestronglyMeasurable]
  have he : (fun z=>f (J z))=logAt C i a t :=
    funext (fun z=>VisitImpulseNativeStaticClockAddress.actual C hH i a t z.1 z.2)
  rw [he]
  exact (VisitImpulseNativeStaticPhaseLog.actual C Λ hΛ β v i a ht).2

end
end ColdStartV13.VisitImpulseNativeStaticSignedPhase
#print axioms ColdStartV13.VisitImpulseNativeStaticSignedPhase.actual
