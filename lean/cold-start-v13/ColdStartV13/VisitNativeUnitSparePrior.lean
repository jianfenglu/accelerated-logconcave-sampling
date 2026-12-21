import ColdStartV13.VisitActualSpareDisintegration
import ColdStartV13.VisitTerminalUnitTaggedDensity
namespace ColdStartV13.VisitNativeUnitSparePrior
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitNativeSpareReadSplit
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.VisitController ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitSpareReadNormalization ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
noncomputable section
set_option maxHeartbeats 1500000

theorem retaining_product {A E V : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V]
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A E) [IsMarkovKernel K]
    (F : A×E→V) (hF : Measurable F) :
    (ν ⊗ₘ K).map (fun z=>(z.1,F z)) = ν ⊗ₘ retainingMap K F := by
  let G := fun z : A×E=>(z.1,F z)
  let : IsMarkovKernel (retainingMap K F) := retainingMap_markov K hF
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_fst.prodMk hF)]
  change (∫⁻ z,f (G z) ∂ν ⊗ₘ K)=_
  have hG : Measurable (f ∘ G) := hf.comp (measurable_fst.prodMk hF)
  change (∫⁻ z,(f ∘ G) z ∂ν ⊗ₘ K)=_
  rw [Measure.lintegral_compProd hG,Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hfa : Measurable (fun b : V=>f (a,b)) := hf.comp measurable_prodMk_left
  have hFa : Measurable (fun b : E=>F (a,b)) := hF.comp measurable_prodMk_left
  rw [retainingMap_apply K hF,lintegral_map hfa hFa]
  rfl

theorem native_unit {d n : ℕ} (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (A : ArraySpace (n+1) d) (P : Space d) :
    let Y := replaceProjection (lift (spareCompletion η)) P A
    readBlock (Fin.last n) Y =
      retainedResidual (∑i,(η i)^2) (contraction η ((0:Space d),Y)) P := by
  intro Y
  have hJ : (lift (d:=d) (spareCompletion η)).adjoint.comp (lift (spareCompletion η))=ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (spareCompletion_unit η (hη.trans (by norm_num)))
  have hR := read_replacement (lift (spareCompletion η)) hJ P A
  have hs := read_split η Y
  have hS : contraction η ((0:Space d),Y) + Real.sqrt (1-∑i,(η i)^2) • readBlock (Fin.last n) Y=P :=
    hs.symm.trans hR
  exact full_spare_eq_residual (by linarith) _ _ _ hS

theorem unit_joint {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    let M := lawSource B η C ρ τ
    letI := lawSource_prob B hB η C hC ρ τ
    let U := (ρ.prod τ).map (fun z : (Space d×Space d)×R=>
      (z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2)))
    (U.map C).map (split (Fin.last n)) =
      M.fst ⊗ₘ sourceSparePrior M.condKernel (fun _=>∑i,(η i)^2) (contraction η ∘ C.symm) := by
  intro M U
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ τ
  let j := Fin.last n
  let c := ∑i,(η i)^2
  let m := contraction η ∘ C.symm
  let H := fun z : (Space d×Space d)×R=>(z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2))
  let L := fun z : State d (n+1)×Space d=>retainedResidual c (m z.1) z.2
  have hH : Measurable H := by unfold H replaceProjection; fun_prop
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hL : Measurable L := by unfold L retainedResidual; fun_prop
  have hM := latent_measurable B hB η C hC
  have hG := measurable_fst.prodMk hL
  change (((ρ.prod τ).map H).map C).map (split j) = M.fst ⊗ₘ retainingMap M.condKernel L
  rw [Measure.map_map (split_cont j).measurable hC.measurable,
    Measure.map_map ((split_cont j).measurable.comp hC.measurable) hH,
    ←retaining_product M.fst M.condKernel L hL,M.disintegrate M.condKernel]
  change _ = ((ρ.prod τ).map (latentMap B η C)).map (fun z=>(z.1,L z))
  rw [Measure.map_map hG hM]
  congr 1
  funext z
  change split j (C (H z)) = (C (erase j (H z)),L (latentMap B η C z))
  rw [split_C C j hs ht]
  apply Prod.ext
  · rfl
  · change peek j (H z)=retainedResidual c (contraction η (C.symm (C (erase j (H z))))) z.1.1
    rw [Equiv.symm_apply_apply,contraction_erase]
    exact native_unit η hη (B z.2) z.1.1

/-- The fixed retained law and latent kernel for finite precisions are
identically those of the genuine original, unattenuated tagged β=1 draw. -/
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1)
    (C : State d ((paddedRows grid H nw g₁ g₂).length+1)≃State d ((paddedRows grid H nw g₁ g₂).length+1))
    (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀ x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (ht : ∀ x u,C (x+atom (Fin.last _) u)=C x+atom (Fin.last _) u) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let c := ∑i,(η i)^2
    let m := contraction η ∘ C.symm
    ∃ ν : Measure (State d (n+1)), ∃ K : Kernel (State d (n+1)) (Space d),
      IsProbabilityMeasure ν ∧ IsMarkovKernel K ∧
      ((VisitTerminalUnitTaggedDensity.inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ).map C).map (split (Fin.last n))
        = ν ⊗ₘ sourceSparePrior K (fun _=>c) m ∧
      ∀ {p : ℝ}, 10≤p →
        ((rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p).map C).map (split (Fin.last n))
          = ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p := by
  intro n η c m
  let ρ₀ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ρ₀ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let ρ := ρ₀.map (Prod.swap : Space d×Space d→Space d×Space d)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let B := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ paths)
  have hB : Measurable B := taggedArray_measurable (d:=d) _
  have hη : ∑i,(η i)^2≤1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass grid H nw hg g₁ g₂)
  let M := lawSource B η C ρ (baseMeasure d)
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ (baseMeasure d)
  let U := fun z : (Space d×Space d)×Realization d=>
    (z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2))
  have hU : Measurable U := by unfold U replaceProjection; fun_prop
  have hUr : VisitTerminalUnitTaggedDensity.inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ =
      (ρ.prod (baseMeasure d)).map U := by
    have he := Measure.map_prod_map ρ₀ (baseMeasure d) measurable_swap (measurable_id : Measurable (id : Realization d→Realization d))
    rw [Measure.map_id] at he
    change _ = ((ρ₀.map Prod.swap).prod (baseMeasure d)).map U
    rw [he,Measure.map_map hU (measurable_swap.prodMap measurable_id)]
    rfl
  refine ⟨M.fst,M.condKernel,inferInstance,inferInstance,?_,?_⟩
  · rw [hUr]
    exact unit_joint B hB η hη C hC hI hs ht ρ (baseMeasure d)
  · intro p hp
    exact joint B hB η hη C hC hI hs ht ρ (baseMeasure d) hp
end
end ColdStartV13.VisitNativeUnitSparePrior
#print axioms ColdStartV13.VisitNativeUnitSparePrior.actual
