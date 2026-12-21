import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.VisitActualMixedArrayDensity
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitRetainedArrayBayes
import ColdStartV13.VisitSubarrayCoordinates
/-! Original conditioned raw-law proof and literal scalar fibre test,
without the unrelated compact terminal column imports. -/

namespace ColdStartV13.V0808InitialRawFibreShort
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.RetainedWarmLikelihood
noncomputable section
variable {n d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace n d

/-- The actual law used by the coefficient prices has the standard
independent remainder and its own normalized retained OU read. -/
theorem canonical (μ : Measure X) [IsProbabilityMeasure μ] (Q : X→L[ℝ]Y) (β : ℝ) :
    (sourceRetainedJoint μ Q β).fst =
      ((retainedLaw μ β).prod (stdGaussian Y)).map
        (fun z=>replaceProjection Q z.1 z.2) := by
  let f := fun a : X×Y=>replaceProjection Q a.1 a.2
  let obs := fun a : X×X=>β • a.1+√(1-β^2) • a.2
  have hf : Measurable f := by unfold f replaceProjection; fun_prop
  have ho : Measurable obs := by unfold obs; fun_prop
  unfold sourceRetainedJoint Measure.fst retainedLaw
  rw [Measure.map_map measurable_fst (by unfold replaceProjection;fun_prop)]
  have hprod := Measure.map_prod_map (μ.prod (stdGaussian X)) (stdGaussian Y) ho measurable_id
  rw [Measure.map_id] at hprod
  rw [hprod,Measure.map_map hf (ho.prodMap measurable_id)]
  rfl

set_option maxHeartbeats 1500000 in
/-- Push the verified same actual position/read/remainder law through
the inverse rank-one coordinates. The actual compact finite-p raw
array is a canonical rank-one array over the same observed position
and latent conditional source; no synthetic substitute is used. -/
theorem actual_conditioned {grid : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (H nw time : ℕ) (hgrid : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let G := stdGaussian X
    let raw := fun u : (X×X)×(Realization d×X)=>
      attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) u.1.1
        (taggedArray tags u.2.1,u.2.2)
    (((μ.prod (Measure.dirac x)).prod ((baseMeasure d).prod G)).map raw)=
      (sourceRetainedJoint μ Q β).fst := by
  intro n tags η e β j a Q₁ Q G raw
  let ρ := μ.prod (Measure.dirac x)
  let L := fun z : (X×X)×(Realization d×X)=>((Q.adjoint (raw z),z.1.2),remainder Q (raw z))
  let W := fun z : (X×X)×X=>(gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2)
  let J := fun z : (X×X)×ArraySpace (n+1) d=>z.2+Q z.1.1
  have hRaw : Measurable raw := by
    let f := fun z : X×(ArraySpace (n+1) d×X)=>
      attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1 z.2
    let g := fun z : (X×X)×(Realization d×X)=>
      (z.1.1,(taggedArray (d:=d) tags z.2.1,z.2.2))
    have hF : Measurable f := by unfold f attenuateSample replaceProjection;fun_prop
    have hG : Measurable g := (measurable_fst.comp measurable_fst).prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hF.comp hG
  have hL : Measurable L :=
    (((Q.adjoint.continuous.measurable.comp hRaw)).prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((remainder Q).continuous.measurable.comp hRaw)
  have hW : Measurable W := by unfold W gainRead;fun_prop
  have hJ : Measurable J := by unfold J;fun_prop
  have hEq : J ∘ L=raw := by
    funext z
    change (remainder Q) (raw z)+Q (Q.adjoint (raw z))=raw z
    simp only [remainder,sub_apply,id_apply,comp_apply,sub_add_cancel]
  have hExact := actual_mixed_position_chart_law (d:=d) ρ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change (ρ.prod ((baseMeasure d).prod G)).map L=
    ((ρ.prod G).map W).prod ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) at hExact
  rw [←hEq,←Measure.map_map hJ hL,hExact,canonical]
  let first := fun z : (X×X)×X=>gainRead β (√(1-β^2)) z.1.1 z.2
  let U := fun z : X×ArraySpace (n+1) d=>replaceProjection Q z.1 z.2
  have hU : Measurable U := by unfold U replaceProjection;fun_prop
  have hFirst : ((ρ.prod G).map W).map Prod.fst=retainedLaw μ β := by
    rw [Measure.map_map measurable_fst hW]
    change (ρ.prod G).map first=_
    let D := Prod.map (Prod.fst : X×X→X) (id : X→X)
    have hD : Measurable D := measurable_fst.prodMap measurable_id
    let A := fun z : X×X=>gainRead β (√(1-β^2)) z.1 z.2
    have hA : Measurable A := by unfold A gainRead;fun_prop
    change (ρ.prod G).map (A ∘ D)=_
    rw [←Measure.map_map hA hD]
    unfold D
    rw [←Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_id]
    unfold ρ
    rw [measurePreserving_fst.map_eq]
    rfl
  let J₀ := fun z : X×ArraySpace (n+1) d=>z.2+Q z.1
  let T := Prod.map (Prod.fst : X×X→X) (id : ArraySpace (n+1) d→ArraySpace (n+1) d)
  let T' := Prod.map (id : X→X) (remainder Q)
  have hJ₀ : Measurable J₀ := by unfold J₀;fun_prop
  have hT : Measurable T := measurable_fst.prodMap measurable_id
  have hT' : Measurable T' := measurable_id.prodMap (remainder Q).continuous.measurable
  have hJ' : J=J₀ ∘ T := rfl
  have hEq' : U=J₀ ∘ T' := by
    funext z
    exact replaceProjection_split Q z.1 z.2
  change (((ρ.prod G).map W).prod ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q))).map J=
    ((retainedLaw μ β).prod (stdGaussian (ArraySpace (n+1) d))).map U
  rw [hJ',←Measure.map_map hJ₀ hT,hEq',←Measure.map_map hJ₀ hT']
  unfold T T'
  have hret : Measurable (fun z : X×X=>β • z.1+√(1-β^2) • z.2) := by fun_prop
  let : IsProbabilityMeasure (retainedLaw μ β) :=
    (Measure.isProbabilityMeasure_map_iff hret.aemeasurable).2 inferInstance
  rw [←Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_id,hFirst,
    ←Measure.map_prod_map _ _ measurable_id (remainder Q).continuous.measurable,Measure.map_id]

end
end ColdStartV13.V0808InitialRawFibreShort


namespace ColdStartV13.V0808InitialRawFibreShort
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal
noncomputable section

/-- The root remembers the first phase coordinate. Swap in the literal
raw construction is undone before disintegrating the same phase law. -/
theorem swap_phase_test {X W Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace W] [MeasurableSpace Y]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (G : Measure W) [SFinite G]
    (F : (X×X)×W→Y) (hF : Measurable F) (T : Y→ℝ≥0∞) (hT : Measurable T) :
    (∫⁻ y,T y ∂((((Λ.map (Prod.swap : X×X→X×X)).prod G).map F)))=
      ∫⁻ x,∫⁻ v,∫⁻ w,T (F ((v,x),w)) ∂G ∂Λ.condKernel x ∂Λ.fst := by
  let R := T ∘ F
  have hm : Measurable R := hT.comp hF
  have hR : Measurable (fun z : X×X=>∫⁻ w,R (z,w) ∂G) := hm.lintegral_prod_right'
  have hg : Measurable (fun z : X×X=>∫⁻ w,R (z.swap,w) ∂G) := hR.comp measurable_swap
  calc
    _ = ∫⁻ z,R z ∂((Λ.map (Prod.swap : X×X→X×X)).prod G) := lintegral_map (f:=T) (g:=F) hT hF
    _ = ∫⁻ z,∫⁻ w,R (z,w) ∂G ∂Λ.map Prod.swap := lintegral_prod R hm.aemeasurable
    _ = ∫⁻ z,∫⁻ w,R (z.swap,w) ∂G ∂Λ := lintegral_map hR measurable_swap
    _ = _ := by
      nth_rw 1 [←Λ.disintegrate Λ.condKernel]
      exact Measure.lintegral_compProd hg

/-- The elementary attenuation is measurable before substituting the
large actual padded column and tag-dependent coefficients. -/
theorem attenuation_measurable {d n : ℕ} (Q₁ Q₂ : Space d→L[ℝ]ArraySpace n d) (a b : ℝ) :
    Measurable (fun v : Space d×(ArraySpace n d×Space d)=>
       attenuateSample Q₁ Q₂ a b v.1 v.2) := by
  unfold attenuateSample replaceProjection
  fun_prop

variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Exact conditional fibre rewrite for every measurable nonnegative
test on the original padded mixed finite-precision array; same tag
realization, same X, and the actual position conditional momentum. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid)
    (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p)
    (T : State d ((paddedRows grid H nw g₁ g₂).length+1)→ℝ≥0∞) (hT : Measurable T) :
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    (∫⁻ y,T y ∂μ)=∫⁻ x,∫⁻ y,T (x,y) ∂(sourceRetainedJoint (Λ.condKernel x)
      (lift (d:=d) b) (precisionGain p)).fst ∂Λ.fst := by
  intro μ Λ n η b
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let B := ArraySpace (n+1) d
  let W := Realization d×X
  let G : Measure W := (baseMeasure d).prod (stdGaussian X)
  let tags := actualMixedTags H time g₁ g₂ paths
  let β := precisionGain p
  let e := spareCompletion η
  let j := Fin.last n
  let a := spareGain e j β
  let R := fun z : (X×X)×W=>attenuateSample (lift (d:=d) e) (lift (basis j)) a (√(1-a^2))
    z.1.1 (taggedArray tags z.2.1,z.2.2)
  let C := fun z : (X×X)×W=>(z.1.2,R z)
  have hR : Measurable R := by
    let f : X×(B×X)→B := fun v=>
      attenuateSample (lift (d:=d) e) (lift (basis j)) a (√(1-a^2)) v.1 v.2
    let g : (X×X)×W→X×(B×X) := fun z=>(z.1.1,(taggedArray tags z.2.1,z.2.2))
    have hF : Measurable f := attenuation_measurable (lift (d:=d) e) (lift (basis j)) a (√(1-a^2))
    have hTags : Measurable (fun z : (X×X)×W=>taggedArray (d:=d) tags z.2.1) :=
      (taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)
    have hG : Measurable g := (measurable_fst.comp measurable_fst).prodMk
      (hTags.prodMk (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hF.comp hG
  have hC : Measurable C := (measurable_snd.comp measurable_fst).prodMk hR
  change (∫⁻ y,T y ∂((((Λ.map (Prod.swap : X×X→X×X)).prod G).map C)))=_
  rw [swap_phase_test Λ G C hC T hT]
  apply lintegral_congr
  intro x
  have hx := V0808InitialRawFibreShort.actual_conditioned (Λ.condKernel x) x H nw time hg
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change ((((Λ.condKernel x).prod (Measure.dirac x)).prod G).map R)=
    (sourceRetainedJoint (Λ.condKernel x) (lift (d:=d) b) β).fst at hx
  have hTx : Measurable (fun y : B=>T (x,y)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  rw [←hx,lintegral_map (f:=fun y : B=>T (x,y)) (g:=R) hTx hR]
  have hm : Measurable (fun z : (X×X)×W=>T (x,R z)) := hT.comp (measurable_const.prodMk hR)
  rw [lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro v
  rw [lintegral_dirac]

end
end ColdStartV13.V0808InitialRawFibreShort

#assert_standard_axioms ColdStartV13.V0808InitialRawFibreShort.actual_conditioned
#print axioms ColdStartV13.V0808InitialRawFibreShort.actual_conditioned
#assert_standard_axioms ColdStartV13.V0808InitialRawFibreShort.actual
#print axioms ColdStartV13.V0808InitialRawFibreShort.actual
