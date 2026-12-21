import ColdStartV13.VisitNativeSpareReadSplit
import ColdStartV13.VisitNativeRetainedAffine
import ColdStartV13.VisitPhysicalSourceKernels
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
namespace ColdStartV13.VisitActualRetainedSource
open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
open ColdStartV13.VisitNativeSpareReadSplit ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitController ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitGaussianSupply
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitGainColumnPhysicalSplit ColdStartV13.VisitGainNativeSpare
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitSpareReadNormalization
noncomputable section
set_option maxHeartbeats 1500000

def split {d n : ℕ} (j : Fin n) (x : State d n) : State d n×Space d := (erase j x,peek j x)

theorem erase_cont {d n : ℕ} (j : Fin n) : Continuous (erase (d:=d) j) := by
  unfold erase
  fun_prop

theorem split_cont {d n : ℕ} (j : Fin n) : Continuous (split (d:=d) j) :=
  (erase_cont j).prodMk (peek j).continuous

theorem split_C {d n : ℕ} (C : State d n≃State d n) (j : Fin n)
    (hs : ∀x,peek j (C x)=peek j x)
    (ht : ∀x u,C (x+atom j u)=C x+atom j u) (x : State d n) :
    split j (C x)=(C (erase j x),peek j x) := by
  have h := ht x (-peek j x)
  rw [map_neg,←sub_eq_add_neg,←sub_eq_add_neg] at h
  exact Prod.ext (by unfold split erase; rw [hs,h]) (hs x)

theorem erase_last_eq {d n : ℕ} (X : Space d) (Y S : ArraySpace (n+1) d)
    (h : ∀i : Fin n,readBlock i.castSucc S=readBlock i.castSucc Y) :
    erase (Fin.last n) (X,S)=erase (Fin.last n) (X,Y) := by
  apply Prod.ext (by rfl)
  ext ij
  obtain ⟨i,j⟩ := ij
  change S (i,j)-basis (Fin.last n) i * (readBlock (Fin.last n) S) j =
    Y (i,j)-basis (Fin.last n) i * (readBlock (Fin.last n) Y) j
  induction i using Fin.lastCases with
  | last => simp [basis,readBlock_apply]
  | cast i =>
      have hi := congrArg (fun w : Space d=>w j) (h i)
      simp only [basis,Fin.castSucc_ne_last,↓reduceIte,zero_mul,sub_zero]
      exact hi

def contraction {d n : ℕ} (η : Fin n→ℝ) : State d (n+1)→L[ℝ]Space d :=
  (lift (nonspare η)).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)

theorem contraction_erase {d n : ℕ} (η : Fin n→ℝ) (x : State d (n+1)) :
    contraction η (erase (Fin.last n) x)=contraction η x := by
  have hz (u : Space d) : contraction η (atom (Fin.last n) u)=0 := by
    change (lift (nonspare η)).adjoint (atom (Fin.last n) u).2=0
    rw [read_atom]
    simp [nonspare]
  rw [erase,map_sub,hz,sub_zero]

def latentMap {R : Type*} {d n : ℕ} (B : R→ArraySpace (n+1) d) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (z : (Space d×Space d)×R) : State d (n+1)×Space d :=
  let Y := replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2)
  (C (erase (Fin.last n) (z.1.2,Y)),z.1.1)

theorem latent_measurable {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) :
    Measurable (latentMap B η C) := by
  let Y := fun z : (Space d×Space d)×ArraySpace (n+1) d =>
    (C (erase (Fin.last n) (z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 z.2)),z.1.1)
  have hY : Continuous Y := by
    unfold Y replaceProjection
    exact (hC.comp ((erase_cont _).comp (by fun_prop))).prodMk (by fun_prop)
  exact hY.measurable.comp (measurable_id.prodMap hB)

def lawSource {R : Type*} [MeasurableSpace R] {d n : ℕ} (B : R→ArraySpace (n+1) d) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (ρ : Measure (Space d×Space d)) (τ : Measure R) :
    Measure (State d (n+1)×Space d) :=
  (ρ.prod τ).map (latentMap B η C)

theorem lawSource_prob {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    IsProbabilityMeasure (lawSource B η C ρ τ) := 
  (Measure.isProbabilityMeasure_map_iff (latent_measurable B hB η C hC).aemeasurable).2 inferInstance

theorem joint {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    let M := lawSource B η C ρ τ
    letI := lawSource_prob B hB η C hC ρ τ
    ∀ {p : ℝ}, 10≤p →
    let c := ∑i,(η i)^2
    let j := Fin.last n
    let a := spareGain (spareCompletion η) j (precisionGain p)
    let raw := (ρ.prod (τ.prod (stdGaussian (Space d)))).map
      (fun z : (Space d×Space d)×(R×Space d) =>
        (z.1.2,attenuateSample (lift (spareCompletion η)) (lift (basis j)) a (Real.sqrt (1-a^2))
          z.1.1 (B z.2.1,z.2.2)))
    (raw.map C).map (split j) =
      M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>c) (contraction η ∘ C.symm) p := by
  intro M p hp c j a raw
  let Γ := stdGaussian (Space d)
  let S := fun z : (Space d×Space d)×(R×Space d) =>
    (z.1.2,attenuateSample (lift (spareCompletion η)) (lift (basis j)) a (Real.sqrt (1-a^2))
      z.1.1 (B z.2.1,z.2.2))
  let m := (contraction η ∘ C.symm)
  let A : ((Space d×Space d)×R)×Space d ≃ᵐ (Space d×Space d)×(R×Space d) := MeasurableEquiv.prodAssoc
  let G := fun z : (State d (n+1)×Space d)×Space d=>
    (z.1.1,sourceSpareRow c p (m z.1.1) (z.1.2,z.2))
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hL := latent_measurable B hB η C hC
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ τ
  have hG : Measurable G := by
    unfold G sourceSpareRow
    exact (measurable_fst.comp measurable_fst).prodMk (by fun_prop)
  have hS : Measurable S := by
    unfold S attenuateSample replaceProjection
    fun_prop
  change (((ρ.prod (τ.prod Γ)).map S).map C).map (split j) =
    M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>c) m p
  rw [Measure.map_map (split_cont j).measurable hC.measurable,
    Measure.map_map ((split_cont j).measurable.comp hC.measurable) hS,
    ←(measurePreserving_prodAssoc ρ τ Γ).map_eq,
    Measure.map_map (((split_cont j).measurable.comp hC.measurable).comp hS) A.measurable]
  calc
    _ = ((ρ.prod τ).prod Γ).map (G ∘ (Prod.map (latentMap B η C) id)) := by
      congr 1
      funext z
      have h := native_spare η hη hp z.1.1.1 (B z.1.2) z.2
      rcases h with ⟨hE,hP⟩
      change split j (C (S (A z)))=G (Prod.map (latentMap B η C) id z)
      rw [split_C C j hs ht]
      let Y := replaceProjection (lift (spareCompletion η)) z.1.1.1 (B z.1.2)
      change (C (erase j (S (A z))),peek j (S (A z))) =
        (C (erase j (z.1.1.2,Y)),sourceSpareRow c p (contraction η (C.symm (C (erase j (z.1.1.2,Y))))) (z.1.1.1,z.2))
      rw [Equiv.symm_apply_apply,contraction_erase]
      apply Prod.ext
      · exact congrArg C (erase_last_eq z.1.1.2 _ _ hE)
      · change _ = sourceSpareRow c p (contraction η (z.1.1.2,Y)) (z.1.1.1,z.2)
        have hgain : retainedGain c p = a := (native_gain η hη hp).symm
        unfold sourceSpareRow
        rw [hgain]
        exact hP
    _ = (M.prod Γ).map G := by
      rw [←Measure.map_map hG (hL.prodMap measurable_id),
        ←Measure.map_prod_map _ _ hL measurable_id,Measure.map_id]
      rfl
    _ = _ := by
      conv_lhs => rw [←M.disintegrate M.condKernel]
      exact sourceSpareJoint_eq M.fst M.condKernel measurable_const hm p
end
end ColdStartV13.VisitActualRetainedSource
#print axioms ColdStartV13.VisitActualRetainedSource.joint
