import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldUnitInput
import ColdStartV13.V0808InitialHeldFromUnitAndHigh
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitMomentumRegression

set_option maxHeartbeats 1500000

/-! Exact exercise of the original beta-one plus independent spare noise draw, and the corresponding retained law after the same chart. -/
namespace ColdStartV13.V0808InitialHeldPhysicalHighSplit
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal MeasureTheory ProbabilityTheory BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint precisionGain spareGain)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitSpareAttenuation (attenuateSample shrink)
open ColdStartV13.VisitRankOneGaussian (remainder replaceProjection)
open ColdStartV13.VisitActualMixedGainTape (actualMixedTags)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.V0808InitialHeldSideAE (split spare eraseArray)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.VisitParametricRetainedMap (noisy_retainingMap_law)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => State d n

def attenBefore (j : Fin n) (α : ℝ) (y : M×X) : M :=
  (y.1.1,shrink (lift (basis j)) α y.1.2+Real.sqrt (1-α^2) • lift (basis j) y.2)

theorem atten_add (j : Fin n) (α : ℝ) (z : M×X) :
    attenBefore j α z=
      z.1+atom j (α • spare j z.1+Real.sqrt (1-α^2) • z.2-spare j z.1) := by
  let Q := lift (d:=d) (basis j)
  let s := spare j z.1
  have hs : Q.adjoint z.1.2=s := by
    ext i
    change (lift (basis j)).adjoint z.1.2 i=(readBlock j z.1.2) i
    rw [basis_adjoint,readBlock_apply]
  apply Prod.ext
  · change z.1.1=z.1.1+0
    simp
  · change shrink Q α z.1.2+Real.sqrt (1-α^2) • Q z.2=
      z.1.2+Q (α • s+Real.sqrt (1-α^2) • z.2-s)
    unfold shrink remainder
    simp only [add_apply,sub_apply,smul_apply,comp_apply,id_apply,hs,map_sub,map_add,map_smul]
    abel

theorem split_atom (j : Fin n) (y : M) (u : X) :
    split j (y+atom j u)=((split j y).1,(split j y).2+u) := by
  have h : spare j (y+atom j u)=spare j y+u := by
    change peek j (y+atom j u)=peek j y+u
    simp [peek_atom]
  apply Prod.ext _ h
  apply Prod.ext
  · change y.1+0=y.1
    simp
  · change y.2+lift (basis j) u-lift (basis j) (spare j (y+atom j u))=
      y.2-lift (basis j) (spare j y)
    rw [h,map_add]
    abel

theorem high_law (j : Fin n) (α : ℝ) (E : M≃M) (hE : Continuous E)
    (hs : ∀y,peek j (E y)=peek j y) (ht : ∀y u,E (y+atom j u)=E y+atom j u)
    (Γ₁ ν : Measure M) [IsProbabilityMeasure ν] (κ : Kernel M X) [IsMarkovKernel κ]
    (hUnit : (Γ₁.map E).map (split j)=ν ⊗ₘ κ) :
    ((((Γ₁.prod (stdGaussian X)).map (attenBefore j α)).map E).map (split j))=
      ν ⊗ₘ observe κ α := by
  let G := stdGaussian X
  let S := fun z : (M×X)×X=>(z.1.1,α • z.1.2+Real.sqrt (1-α^2) • z.2)
  have mSplit : Measurable (split (d:=d) j) := by
    unfold split eraseArray spare
    exact (measurable_fst.prodMk (measurable_snd.sub
      ((lift (basis j)).continuous.measurable.comp ((readBlock j).continuous.measurable.comp measurable_snd)))).prodMk
      ((readBlock j).continuous.measurable.comp measurable_snd)
  have hProb : IsProbabilityMeasure ((Γ₁.map E).map (split j)) := by
    rw [hUnit]
    infer_instance
  let : IsProbabilityMeasure Γ₁ :=
    (Measure.isProbabilityMeasure_map_iff hE.measurable.aemeasurable).1
      ((Measure.isProbabilityMeasure_map_iff mSplit.aemeasurable).1 hProb)
  have mA : Measurable (attenBefore (d:=d) j α) := by
    unfold attenBefore
    fun_prop
  have mS : Measurable S := by unfold S; fun_prop
  have hEq : ((split j) ∘ E) ∘ attenBefore j α=
      S ∘ Prod.map ((split j) ∘ E) id := by
    funext z
    change split j (E (attenBefore j α z))=( (split j (E z.1)).1,
      α • (split j (E z.1)).2+Real.sqrt (1-α^2) • z.2)
    rw [atten_add,ht,split_atom]
    have hP : spare j (E z.1)=spare j z.1 := hs _
    apply Prod.ext
    · rfl
    · change spare j (E z.1)+(α • spare j z.1+Real.sqrt (1-α^2) • z.2-spare j z.1)=
        α • spare j (E z.1)+Real.sqrt (1-α^2) • z.2
      rw [hP]
      abel
  rw [Measure.map_map mSplit hE.measurable,Measure.map_map (mSplit.comp hE.measurable) mA,hEq,
    ←Measure.map_map mS ((mSplit.comp hE.measurable).prodMap measurable_id),
    ←Measure.map_prod_map Γ₁ G (mSplit.comp hE.measurable) measurable_id,Measure.map_id,
    ←Measure.map_map mSplit hE.measurable,hUnit]
  exact noisy_retainingMap_law ν κ G
    (show Measurable (fun z : M×(X×X)=>α • z.2.1+Real.sqrt (1-α^2) • z.2.2) by fun_prop)

theorem gain_exact (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p)=absoluteGain (∑i,(η i)^2) p := by
  have hc : 0≤1-(∑i,(η i)^2) := sub_nonneg.mpr (hη.trans (by norm_num))
  have hp₀ : 0≤p/(1+p) := div_nonneg (by linarith only [hp]) (by linarith only [hp])
  simp only [spareGain,spareCompletion,Fin.snoc_last,precisionGain,absoluteGain,spareVariance]
  rw [Real.sq_sqrt hp₀,Real.sq_sqrt hc,sub_sub_cancel]

end
end ColdStartV13.V0808InitialHeldPhysicalHighSplit
#assert_standard_axioms ColdStartV13.V0808InitialHeldPhysicalHighSplit.high_law
#assert_standard_axioms ColdStartV13.V0808InitialHeldPhysicalHighSplit.gain_exact

/-! The original scheduled finite raw draw is exactly the original unit
draw with one attenuation of its true spare coordinate. The proof is a
literal rearrangement of the tagged Gaussian and real refreshed phase. -/
namespace ColdStartV13.V0808InitialHeldScheduledAttenuation
open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis precisionGain spareGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitSpareAttenuation (attenuateSample shrink)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitActualMixedGainTape (actualMixedTags taggedArray taggedArray_measurable)
open ColdStartV13.VisitGaussianSupply (baseMeasure Realization)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.V0808InitialHeldPhysicalHighSplit (attenBefore)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
noncomputable section
variable {grid rows d : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ p : ℝ) (paths : Fin nw→List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let α := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let Γ₁ := unitInput F depth ξ hist step H nw time g₁ g₂ paths ζ
    rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p =
      (Γ₁.prod (stdGaussian X)).map (attenBefore (Fin.last n) α) := by
  intro n η α Γ₁
  let Λ := phaseLaw F depth ξ hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let τ := baseMeasure d
  let : IsProbabilityMeasure τ := inferInstance
  let G := stdGaussian X
  let j := Fin.last n
  let tags := actualMixedTags H time g₁ g₂ paths
  let B := taggedArray (d:=d) tags
  let Q := lift (d:=d) (spareCompletion η)
  let S : (X×X)×Realization d→State d (n+1) :=
    fun z=>(z.1.1,replaceProjection Q z.1.2 (B z.2))
  let U : (X×X)×(Realization d×X)→State d (n+1) :=
    fun z=>(z.1.2,attenuateSample Q (lift (basis j)) α (Real.sqrt (1-α^2))
      z.1.1 (B z.2.1,z.2.2))
  let A : ((X×X)×Realization d)×X≃ᵐ (X×X)×(Realization d×X) := MeasurableEquiv.prodAssoc
  let e : X×X≃ᵐ X×X := MeasurableEquiv.prodComm
  have mB : Measurable B := taggedArray_measurable tags
  have mS : Measurable S := by unfold S replaceProjection; fun_prop
  have mU : Measurable U := by unfold U attenuateSample replaceProjection; fun_prop
  have mT : Measurable (attenBefore (d:=d) j α) := by unfold attenBefore; fun_prop
  change (((Λ.map e).prod (τ.prod G)).map U)=(((Λ.prod τ).map S).prod G).map (attenBefore j α)
  have h₀ := Measure.map_prod_map Λ (τ.prod G) e.measurable (measurable_id : Measurable (id : Realization d×X→Realization d×X))
  have h₁ := Measure.map_prod_map (Λ.prod τ) G mS (measurable_id : Measurable (id : X→X))
  rw [Measure.map_id] at h₀ h₁
  rw [h₀,Measure.map_map mU (e.measurable.prodMap measurable_id),
    ←(measurePreserving_prodAssoc Λ τ G).map_eq,
    Measure.map_map (mU.comp (e.measurable.prodMap measurable_id)) A.measurable,
    h₁,Measure.map_map mT (mS.prodMap measurable_id)]
  rfl

end
end ColdStartV13.V0808InitialHeldScheduledAttenuation
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledAttenuation.actual
#print axioms ColdStartV13.V0808InitialHeldScheduledAttenuation.actual
