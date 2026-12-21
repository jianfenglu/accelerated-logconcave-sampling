import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRegularLog
import ColdStartV13.V0808GainChronologicalMixedMarks

/-! The projected chronological marks and canonical Regular frame share
one high compProd measure on a.e. original side. A conditional identity
is transported by equality of kernels a.e. and by the exact OU clock,
not by replacing its versions or the observable. -/
namespace ColdStartV13.V0808GainChronologicalRegularTransport
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalSourceKernels
  (sourceSparePrior sourceSparePrior_markov sourceSpareKernel sourceSpareKernel_apply sourceSpareKernel_markov)
open ColdStartV13.V0808GainSameLawObservation (observeKernel observeKernel_apply)
open ColdStartV13.V0808GainConditionalHaar.SideFibres
  (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_law_is_absolute_observation)
open ColdStartV13.VisitGeneralActualEasyRead (ProjectedMark)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.V0808InitialSideFrame (gain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "A" => ArraySpace m d
local notation "Y" => X×X

/-- The source prior is not itself observed. First reindex the exact
unit source, then apply the literal original upper observation to that
same canonical prior, without reselecting a fixed-side law. -/
theorem high (ν : Measure S) [IsProbabilityMeasure ν]
    (K Q : Kernel S X) [IsMarkovKernel K] [IsMarkovKernel Q]
    (c v : ℝ) (hc : c<1) (hv : 10≤v) (b : S→X) (hb : Measurable b)
    (hQ : ∀ᵐ y ∂ν,Q y=sourceSparePrior K (fun _=>c) b y) :
    let R := retainedSwap ν
    letI : IsProbabilityMeasure R := retainedSwap_prob ν
    let O := sourceSpareKernel K (fun _=>c) b v
    ∀ᵐ a ∂R.fst, ∀ᵐ x ∂R.condKernel a,
      (sideSpareKernel O).comap (Prod.mk a) measurable_prodMk_left x =
        observeKernel (Q.comap (fun x : X=>(x,a)) (measurable_id.prodMk measurable_const))
          (gain c v) x := by
  intro R O
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) b) :=
    sourceSparePrior_markov K measurable_const hb
  have hF : Measure.QuasiMeasurePreserving (Prod.swap : A×X→S) R ν := by
    refine ⟨measurable_swap,?_⟩
    have he : R.map Prod.swap=ν := by
      unfold R retainedSwap
      rw [Measure.map_map measurable_swap MeasurableEquiv.prodComm.measurable]
      exact Measure.map_id
    rw [he]
  have h' : ∀ᵐ z ∂R, Q (Prod.swap z) = sourceSparePrior K (fun _=>c) b (Prod.swap z) :=
    hF.ae hQ
  rw [←R.disintegrate R.condKernel] at h'
  refine (Measure.ae_ae_of_ae_compProd h').mono fun a ha=>ha.mono fun x hx=>?_
  change O (x,a)=observeKernel
    (Q.comap (fun x : X=>(x,a)) (measurable_id.prodMk measurable_const)) (gain c v) x
  rw [sourceSpareKernel_apply K (c:=fun _=>c) measurable_const hb v (x,a) hc,
    observeKernel_apply,Kernel.comap_apply,gain,max_eq_right hv,physical_law_is_absolute_observation,
    (show Q (x,a) = sourceSparePrior K (fun _=>c) b (x,a) from hx)]
  rfl

/-- The constructive ProjectedMark transfers at fixed side to the
canonical high frame, with unchanged high and lower vector observables. -/
theorem projected {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure X) [IsProbabilityMeasure ν] (K Q : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel Q]
    (hK : ∀ᵐ x ∂ν,K x=Q x) {c a v : ℝ} (ha : 10≤a) (hv : 10≤v)
    (F : Y→G) (f : ℝ→Y→G)
    (h : ProjectedMark ν K a (ouPrecisionClock c v) F f) :
    ProjectedMark ν Q a (time (gain c) v) F f := by
  have hL : ν ⊗ₘ K=ν ⊗ₘ Q := Measure.compProd_congr hK
  have hProd :
      ν ⊗ₘ K.prod (Kernel.const X (stdGaussian X)) =
        ν ⊗ₘ Q.prod (Kernel.const X (stdGaussian X)) := by
    apply Measure.compProd_congr
    filter_upwards [hK] with x hx
    simp only [Kernel.prod_apply,Kernel.const_apply,hx]
  have hF : MemLp F 2 (ν ⊗ₘ Q) := by rw [←hL]; exact h.highL2
  refine ⟨h.highMeas,hF,h.fibreCont,?_⟩
  have hce := h.condExp
  dsimp only at hce ⊢
  rw [←hProd]
  filter_upwards [hce,ae_restrict_mem (μ:=volume) measurableSet_Icc] with p hp hs
  rw [V0808GainChronologicalRegularLog.clock_eq c hv (ha.trans hs.1)]
  exact hp

end
end ColdStartV13.V0808GainChronologicalRegularTransport
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRegularTransport.high
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRegularTransport.projected
