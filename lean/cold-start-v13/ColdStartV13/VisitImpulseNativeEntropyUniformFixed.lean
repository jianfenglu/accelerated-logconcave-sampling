import ColdStartV13.VisitImpulseNativeEntropySplitWitness
import ColdStartV13.VisitImpulseNativeStaticPrecision
import ColdStartV13.VisitImpulseNativeStaticSignedPhase
import ColdStartV13.VisitImpulseNativeStaticDefectSplit

namespace ColdStartV13.VisitImpulseNativeEntropyUniformFixed
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open scoped BigOperators ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.VisitImpulseInitialBlockRN
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ExponentialSquareMoment
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeStaticPhaseLog
open ColdStartV13.VisitImpulseCompactObservedRaw
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def root (C : Data d) (w : N C.p h) : Root C.p := ⟨w.val.2.1,w.property.2⟩

def addr (C : Data d) (hH : h+1=C.H) (w : N C.p h) : Prefix C.p C.H :=
  ⟨⟨w.val.1.val,by have := w.property.1; omega⟩,w.val.2.2⟩

private theorem reindex_map {m n : ℕ} (he : m=n) (μ : Measure (State d (m+1))) :
    reindex (congrArg (·+1) he) μ=
      μ.map (Prod.map id (castArray (congrArg (·+1) he))) := by
  subst n
  have hi : (Prod.map id (castArray (d:=d) (rfl : m+1=m+1))) =
      (id : State d (m+1)→State d (m+1)) := by
    funext z
    cases z
    rfl
  rw [hi,Measure.map_id]
  rfl

/-- Original fixed-length impulse entropy bound with a single physical
chart and projected law for **all** precision readouts. The true
projected entropy is independent of the auxiliary precision p,
as needed before taking the original bracket average. -/
theorem actual (C : Data d) (hH : h+1=C.H) (hd : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (Pbase : Measure X) [IsProbabilityMeasure Pbase] :
    let F := C.frame
    let p := C.p
    let n := M p h
    let nw := Wn p h
    let H := h+1
    let n₀ := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n₀→ℝ := fun _=>1
    let eqn : n₀+1=n := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let Λ := phaseLaw F h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
    let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
    let η := paddedCoeff p H nw g₁ g₂
    let e₀ := spareCompletion (reduced η ζ)
    let e := fun j : Fin n=>e₀ (j.cast eqn.symm)
    let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
    let Q := lift (d:=d) e
    let s := sampleLength (1/16) g₁ g₂
    let G := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ (paths p h))
    let R := (heatLaw Pbase 1).prod (stdGaussian X)
    klDiv Λ R≠⊤ →
      ∃ chartLocal : State d n≃State d n, ∃ head : State d n≃ᵐState d n,
        ∃ jRoot : State d n→ℝ,
        (∀ z,jRoot z=defect F z.1 (J.adjoint z.2)+
          (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2)
            (z.1+(1/2:ℝ) • initialBlock F (z.1,J.adjoint z.2)))) ∧
        let Φ := head ∘ chartLocal
        let read := fun z : State d n=>(z.1+((1/2:ℝ)*s) • Q.adjoint z.2-
          (1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)
        let law := (μ₁.map Φ).map read
        let S := (heatLaw Pbase (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X)
        klDiv law S≠⊤ ∧
        ∀ w : ℝ,10≤w →
          let β := precisionGain w
          let v := full β (retained p C.H (fun _=>⟨1,by norm_num⟩) s)
          let gain := spareGain e₀ (Fin.last n₀) β
          let μw := reindex eqn ((Λ.prod ((baseMeasure d).prod (stdGaussian X))).map
            (fun z : (X×X)×(Realization d×X)=>
              (z.1.1,attenuateSample (lift e₀) (lift (basis (Fin.last n₀))) gain
                (Real.sqrt (1-gain^2)) z.1.2 (G z.2.1,z.2.2))))
          (klDiv law S).toReal-(klDiv Λ R).toReal ≤
          (∫ z,jRoot z ∂μw)+∑ u : N p h,
            ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
              ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
  intro F p n nw H n₀ ζ eqn Λ μ₁ η e₀ e J Q s G R hKL
  classical
  have hA : 90≤C.A := by have := C.hA; omega
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
  have hΛ : HasMoment Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).2
  obtain ⟨chartLocal,head,tape,jRoot,_hRun,_hT,_hHead,_hLocal,hRoot,hD,hLocalI,hRI,hM,
    _hSpare,hFin,hEnt⟩ := VisitImpulseNativeEntropySplitWitness.actual hA C.k16 rfl C.cut
      C.hk C.hU C.hsc C.hlip C.x₀ C.hmode h hd ξ history jstep time g₁ g₂ Pbase hKL
  let D := VisitImpulseEntropyChain.defect tape
  have hForce := (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
    C.hU C.hsc C.hlip C.x₀ C.hmode).2.1
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (F.force r) := hForce r hr
  have hDM : Measurable D := by
    have hEq : D=fun z=>∑ u : N p h,rawDefect F g₁ g₂ 1 u z := by
      funext z
      calc
        _ = ((VisitImpulseRawDefectOrder.descending level).map fun u=>rawDefect F g₁ g₂ 1 u z).sum :=
          hD z
        _ = _ := VisitImpulseNativeStaticDefectSplit.descending_sum _
    rw [hEq]
    exact Finset.measurable_sum _ (fun u _=>VisitImpulseNativeCompactDefectMeas.actual F g₁ g₂ 1 u hF)
  have hRM : Measurable jRoot := by
    have he : (fun z=>D z+jRoot z-D z)=jRoot := by funext z; ring
    rw [←he]
    exact hM.sub hDM
  have hRootS : ∀ z a,jRoot (z+atom (Fin.last (physicalCount p h+nw)) a)=jRoot z := by
    intro z a
    rw [hRoot,hRoot]
    exact VisitImpulseNativeStaticDefectSplit.root_spare (p:=p) (h:=h)
      (fun k : X×X=>defect F k.1 k.2+(logDensity Pbase 1 k.1-
        logDensity Pbase (1-(1/2:ℝ)^2) (k.1+(1/2:ℝ) • initialBlock F k))) z a
  refine ⟨chartLocal,head,jRoot,hRoot,hFin,?_⟩
  intro w hw β v gain μw
  have hRootF : (∫ z,jRoot z ∂μ₁)=∫ z,jRoot z ∂μw :=
    VisitImpulseNativeStaticPrecision.actual F C.p1 ξ history jstep time g₁ g₂ jRoot hRM hRootS hw
  let νw : Measure (State d (n₀+1)) :=
    (Λ.prod ((baseMeasure d).prod (stdGaussian X))).map
      (fun z : (X×X)×(Realization d×X)=>
        (z.1.1,attenuateSample (lift (spareCompletion η)) (lift (basis (Fin.last n₀)))
          (spareGain (spareCompletion η) (Fin.last n₀) β)
          (Real.sqrt (1-(spareGain (spareCompletion η) (Fin.last n₀) β)^2))
          z.1.2 (G z.2.1,z.2.2)))
  have hNoRed : μw=reindex eqn νw := by
    dsimp only [μw,νw,gain,e₀]
    rw [show VisitReducedArrayGainGeometry.reduced η ζ=η
      from funext (fun j=>one_mul _)]
  have hμw : μw=νw.map (Prod.map id (castArray eqn)) :=
    hNoRed.trans (reindex_map (paddedRows_length p H nw g₁ g₂) νw)
  have hLocF (u : N p h) : (∫ z,rawDefect F g₁ g₂ 1 u z ∂μ₁)=
      ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
    let f := rawDefect F g₁ g₂ 1 u
    have hf : Measurable f := VisitImpulseNativeCompactDefectMeas.actual F g₁ g₂ 1 u hF
    have hSp : ∀ z a,f (z+atom (Fin.last (physicalCount p h+nw)) a)=f z :=
      VisitImpulseNativeStaticDefectSplit.local_spare F g₁ g₂ 1 u
    have hd₁ : (∫ z,f z ∂μ₁)=∫ z,f z ∂μw :=
      VisitImpulseNativeStaticPrecision.actual F C.p1 ξ history jstep time g₁ g₂ f hf hSp hw
    rw [hd₁,hμw]
    exact VisitImpulseNativeStaticSignedPhase.actual C hH Λ hΛ time g₁ g₂ hw
      (root C u) (addr C hH u) (t:=1) (by norm_num)
  have hSplit := VisitImpulseNativeStaticDefectSplit.actual μ₁ F g₁ g₂ D jRoot hD hLocalI hRI
  refine hEnt.trans_eq ?_
  calc
    _ = _ := hSplit
    _ = (∑ u : N p h, ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst)+
          ∫ z,jRoot z ∂μw := congrArg₂ (·+·) (Finset.sum_congr rfl (fun u _=>hLocF u)) hRootF
    _ = _ := add_comm _ _

end
end ColdStartV13.VisitImpulseNativeEntropyUniformFixed
#print axioms ColdStartV13.VisitImpulseNativeEntropyUniformFixed.actual
