import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRegularTransport
import ColdStartV13.V0808GainChronologicalObservedFubini
import ColdStartV13.V0808GainSameSideRegular

/-! Canonical high kernel for both paired window frames. It is pointwise
the same frame measure at every side, but its actual physical rejoin is
proved a.e. on the original retained measure, with no retiming. -/
namespace ColdStartV13.V0808GainChronologicalHighKernel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom peek)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientPhysicalPath (mass retained_mass)
open V0808GainNativeSplitOrigin.Split (lawSource contraction lawSource_prob)
open V0808GainPhysicalSplitMap (split split_cont)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideFibres
  (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov actual_factor)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainConditionalHaar.KernelSection (compProd_section)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainSameLawObservation (observeKernel observeKernel_apply observeKernel_markov)
open VisitPhysicalSourceKernels
  (sourceSparePrior sourceSpareKernel sourceSpareKernel_markov)
open V0808GainSameSideRegular (frame)
open V0808InitialSideFrame (gain)
open VisitGeneralSideFrame (Frame)
open GaussianSobolev (V)
open scoped ENNReal MeasureTheory ProbabilityTheory ContDiff
noncomputable section
set_option maxHeartbeats 1100000
variable {d n h grid height : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n

def high (ν : Measure (S n)) [IsFiniteMeasure ν] (Q : Kernel (S n) X)
    (c v : ℝ) : Kernel (A n) Y := by
  letI : IsFiniteMeasure (retainedSwap ν) := by
    unfold retainedSwap
    exact ν.isFiniteMeasure_map _
  exact (retainedSwap ν).condKernel ⊗ₖ sideSpareKernel (observeKernel Q (gain c v))

instance high_markov (ν : Measure (S n)) [IsProbabilityMeasure ν] (Q : Kernel (S n) X)
    [IsMarkovKernel Q] (c v : ℝ) : IsMarkovKernel (high ν Q c v) := by
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  let : IsMarkovKernel (observeKernel Q (gain c v)) := observeKernel_markov Q _
  let : IsMarkovKernel (sideSpareKernel (observeKernel Q (gain c v))) := sideSpareKernel_markov _
  change IsMarkovKernel ((retainedSwap ν).condKernel ⊗ₖ
    sideSpareKernel (observeKernel Q (gain c v)))
  infer_instance

theorem sectionLaw (ν : Measure (S n)) [IsProbabilityMeasure ν] (Q : Kernel (S n) X)
    [IsMarkovKernel Q] (c v : ℝ) (a : A n) :
    letI : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
    high ν Q c v a=(retainedSwap ν).condKernel a ⊗ₘ
      observeKernel (Q.comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)) (gain c v) := by
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  let : IsMarkovKernel (observeKernel Q (gain c v)) := observeKernel_markov Q _
  let : IsMarkovKernel (sideSpareKernel (observeKernel Q (gain c v))) := sideSpareKernel_markov _
  change ((retainedSwap ν).condKernel ⊗ₖ sideSpareKernel (observeKernel Q (gain c v))) a = _
  rw [compProd_section]
  congr 1
  ext x s hs
  simp only [Kernel.comap_apply,sideSpareKernel,observeKernel_apply,Prod.swap_prod_mk]

theorem frameLaw {K : Type*} [Fintype K] [DecidableEq K]
    (ν : Measure (S n)) [IsProbabilityMeasure ν] (j : Fin n) (f : S n→ℝ)
    [IsMarkovKernel (canonicalSpare j f)] (c v : ℝ) (a : A n)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (N : X→V K→L[ℝ]X) (ψ : Y→V K) (φ : ℝ→Y→V K) :
    letI := retainedSwap_prob ν
    high ν (canonicalSpare j f) c v a=
      (frame c v j a f ((retainedSwap ν).condKernel a) J hJ N ψ φ).μ := by
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  exact sectionLaw ν (canonicalSpare j f) c v a

theorem rejoined (Λ : Measure Y) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid height) (H : height=h+1) {s v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (E : S (M grid h)≃S (M grid h)) (hE : Continuous E) (hI : Continuous E.symm)
    (hSp : ∀y,peek (Fin.last (physicalCount grid h+size grid h)) (E y)=
      peek (Fin.last (physicalCount grid h+size grid h)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (physicalCount grid h+size grid h)) z)=
      E y+atom (Fin.last (physicalCount grid h+size grid h)) z)
    (Q : Kernel (S (M grid h)) X) [IsMarkovKernel Q] :
    let η := physicalCoeffs (H ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    letI : IsProbabilityMeasure (Λ.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let R := lawSource id η E (Λ.map Prod.swap) (stdGaussian (A (M grid h)))
    letI : IsProbabilityMeasure R := lawSource_prob id measurable_id η E hE (Λ.map Prod.swap) _
    let j := Fin.last (physicalCount grid h+size grid h)
    let m := contraction η ∘ E.symm
    (∀ᵐ y ∂R.fst,Q y=sourceSparePrior R.condKernel (fun _=>c) m y) →
    (((retainedSwap R.fst).fst) ⊗ₘ high R.fst Q c v).map (rejoin j)=observed Λ ζ s v H E := by
  intro η c R j m hQ
  let ρ := Λ.map Prod.swap
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := lawSource_prob id measurable_id η E hE ρ _
  let R₁ := retainedSwap R.fst
  let : IsProbabilityMeasure R₁ := retainedSwap_prob R.fst
  have hMeas : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hc : c<1 := by
    have hc₁ : c≤1/128 := by
      change mass (physicalCoeffs _ s)≤1/128
      rw [physical_mass]
      apply (retained_mass hg _ s).trans
      nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
    linarith
  let O := sourceSpareKernel R.condKernel (fun _=>c) m v
  let : IsMarkovKernel O := sourceSpareKernel_markov R.condKernel measurable_const hMeas v
  let : IsMarkovKernel (sideSpareKernel O) := sideSpareKernel_markov O
  have h₀ := V0808GainChronologicalRegularTransport.high R.fst R.condKernel Q c v hc hv m hMeas hQ
  have hEq : (R₁.condKernel ⊗ₖ sideSpareKernel O)=ᵐ[R₁.fst] high R.fst Q c v := by
    filter_upwards [h₀] with a ha
    let : IsMarkovKernel (observeKernel
      (Q.comap (fun x : X => (x,a)) (measurable_id.prodMk measurable_const)) (gain c v)) :=
      observeKernel_markov _ _
    rw [compProd_section,sectionLaw]
    exact Measure.compProd_congr ha
  have hObs := (V0808GainNativeSplitOrigin.selected Λ hg ζ H hs E hE hI hSp hShift).2 v hv
  let F := side ∘ (split (d:=d) j)
  have hm : Measurable F := side_measurable.comp (split_cont j).measurable
  have he : (observed Λ ζ s v H E).map F=R₁.fst ⊗ₘ high R.fst Q c v := by
    rw [←Measure.map_map side_measurable (split_cont j).measurable]
    change ((observed Λ ζ s v H E).map (split j)).map side=_
    rw [show (observed Λ ζ s v H E).map (split j)=R.fst ⊗ₘ O from hObs,actual_factor R.fst O]
    exact Measure.compProd_congr hEq
  rw [←he,Measure.map_map (rejoin_measurable j) hm,
    show rejoin (d:=d) j ∘ F=id from funext (rejoin_side_split j),Measure.map_id]

#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighKernel.frameLaw
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighKernel.rejoined
end
end ColdStartV13.V0808GainChronologicalHighKernel
