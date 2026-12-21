import ColdStartV13.VisitImpulseNativeStaticActualTape
import ColdStartV13.VisitImpulseNativeStaticKernelMap
import ColdStartV13.VisitImpulseCompactObservedRaw

namespace ColdStartV13.VisitImpulseNativeStaticCompactLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulseNativeStaticFibreLaw
open ColdStartV13.VisitImpulseNativePhaseSource
open scoped ProbabilityTheory
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "Wn" => VisitTerminalAllLabels.size

/-- The literal finite static observation and the literal clock
observation have the same **joint** compact law, including the old
position and the selected spare. In particular their signed integrals
transfer without any new integrability assumption. -/
theorem actual (P : Measure (X×X)) [IsProbabilityMeasure P]
    (hp : 1≤p) (time : ℕ) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let nw := Wn p h
    let H := h+1
    let n := (paddedRows p H nw g₁ g₂).length
    let eqn := paddedRows_length p H nw g₁ g₂
    let η := paddedCoeff p H nw g₁ g₂
    let tags := actualMixedTags H time g₁ g₂ (paths p h)
    let e := spareCompletion η
    let β := precisionGain w
    let j := Fin.last n
    let a := spareGain e j β
    let Q := lift (d:=d) e
    let τ := (baseMeasure d).prod (stdGaussian X)
    let B := fun z : X×(Realization d×X)=>
      attenuateSample Q (lift (basis j)) a (√(1-a^2)) z.1 (taggedArray tags z.2.1,z.2.2)
    let len := sampleLength (1/16) g₁ g₂
    let v := full β (retained p H (ones (p:=p) (h:=h)) len)
    ((P.prod τ).map (raw B)).map
      (Prod.map id (castArray (congrArg (·+1) eqn))) =
      (phase P β v).map (Prod.map id (keep (d:=d) (select (p:=p) (h:=h)))) := by
  intro nw H n eqn η tags e β j a Q τ B len v
  let R : ArraySpace (n+1) d→A := castArray (congrArg (·+1) eqn)
  let U := keep (d:=d) (select (p:=p) (h:=h))
  let K := fibre P.condKernel τ B
  let M := kernel P.condKernel β v
  let ζ : Fin n→ℝ := fun _=>1
  have hη : VisitReducedArrayGainGeometry.reduced (paddedCoeff p H nw g₁ g₂) ζ=
      paddedCoeff p H nw g₁ g₂ := by
    funext i
    change (1:ℝ)*η i=η i
    exact one_mul _
  have hR : Measurable R := by
    have cast_meas {n₁ n₂ : ℕ} (he : n₁=n₂) :
        Measurable (castArray (d:=d) he) := by subst n₂; exact measurable_id
    exact cast_meas _
  have hU : Measurable U := U.continuous.measurable
  have hA := VisitImpulseNativeStaticActualTape.actual P H nw time hp g₁ g₂ (paths p h)
    (paths_inj p h) ζ (fun _=>zero_le_one) (fun _=>le_rfl) hw
  dsimp only at hA
  simp only [hη] at hA
  have hL : (P.prod τ).map (raw B)=P.fst ⊗ₘ K := hA.1
  have hK : ∀ x,K x=(sourceRetainedJoint (P.condKernel x)
      (lift (observedColumn e j β)) β).fst := hA.2
  have hB : Measurable B := by
    let f : X×(ArraySpace (n+1) d×X)→ArraySpace (n+1) d := fun z=>
      attenuateSample Q (lift (basis j)) a (√(1-a^2)) z.1 z.2
    let g := fun z : X×(Realization d×X)=>(z.1,(taggedArray (d:=d) tags z.2.1,z.2.2))
    have hf : Measurable f := by unfold f attenuateSample replaceProjection; fun_prop
    have hg : Measurable g := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hf.comp hg
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hB
  change ((P.prod τ).map (raw B)).map (Prod.map id R) =
    (P.fst ⊗ₘ M).map (Prod.map id U)
  rw [hL,VisitImpulseNativeStaticKernelMap.actual _ K R hR,
    VisitImpulseNativeStaticKernelMap.actual _ M U hU]
  apply congrArg (fun S : Kernel X A=>P.fst ⊗ₘ S)
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ hR,Kernel.map_apply _ hU,hK]
  change ((sourceRetainedJoint (P.condKernel x) (lift (observedColumn e j β)) β).fst).map R =
    (kernel P.condKernel β v x).map U
  rw [kernel_apply]
  unfold R
  rw [cast_source,cast_observed eqn η β]
  exact (VisitImpulseCompactConditionalSource.actual (d:=d) (h:=h) hp
    (P.condKernel x) g₁ g₂ hw).symm

end
end ColdStartV13.VisitImpulseNativeStaticCompactLaw
#print axioms ColdStartV13.VisitImpulseNativeStaticCompactLaw.actual
