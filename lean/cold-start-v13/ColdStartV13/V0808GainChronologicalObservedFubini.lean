import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLowerLaw

/-! Exact signed original fixed-length chronological expectation. A
native scalar, including the sum of the two mixed traces, is moved
through the actual coordinate rejoin and disintegrated in the true
retained side. No replacement law, pointwise absolute value, rate
bound, or fibrewise integrability premise is introduced. -/
namespace ColdStartV13.V0808GainChronologicalObservedFubini
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.V0808GainNativeSplitOrigin.Split (contraction lawSource lawSource_prob)
open ColdStartV13.V0808GainPhysicalSplitMap (split split_cont)
open ColdStartV13.V0808GainConditionalHaar.SideMap (side side_measurable)
open ColdStartV13.V0808GainConditionalHaar.SideFibres
  (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov actual_factor)
open ColdStartV13.V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open ColdStartV13.V0808GainConditionalHaar.KernelSection (compProd_section)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSpareKernel sourceSpareKernel_markov)
open ColdStartV13.V0808GainChronologicalLowerLaw (atSide)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.V0808InitialSideFrame (gain)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {d h grid height : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d
local notation "S" => State d (M grid h)
local notation "j" => Fin.last (physicalCount grid h+size grid h)

private theorem integral_disintegration {U V W : Type*}
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (Γ : Measure U) (ν : Measure V) [SFinite ν]
    (K : Kernel V W) [IsSFiniteKernel K]
    (G : U→V×W) (hG : Measurable G) (F : U→ℝ) (F₀ : V×W→ℝ) (hF₀ : Measurable F₀)
    (hFG : F₀ ∘ G=F) (hLaw : Γ.map G=ν ⊗ₘ K) (hFin : Integrable F Γ) :
    (∫y,F y ∂Γ)=∫a,∫z,F₀ (a,z) ∂K a ∂ν := by
  have iF₀ : Integrable F₀ (Γ.map G) :=
    (integrable_map_measure hF₀.aestronglyMeasurable hG.aemeasurable).2 (hFG.symm ▸ hFin)
  have h0 := integral_map (μ:=Γ) hG.aemeasurable hF₀.aestronglyMeasurable
  change (∫z,F₀ z ∂Γ.map G)=∫z,(F₀ ∘ G) z ∂Γ at h0
  rw [hFG,hLaw] at h0
  rw [hLaw] at iF₀
  rw [←h0,Measure.integral_compProd iF₀]

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hGrid : 1≤grid)
    (ζ : Reduction grid height) (H : height=h+1) {s p v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hpv : p<v)
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (hSp : ∀y,peek j (E y)=peek j y) (hShift : ∀y z,E (y+atom j z)=E y+atom j z)
    (F : S→ℝ) (hF : Measurable F) :
    let η := physicalCoeffs (H ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M₀ := lawSource id η E ρ (stdGaussian A)
    let R := retainedSwap M₀.fst
    let m := contraction η ∘ E.symm
    let Γ := observed Λ ζ s p H E
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    letI : IsProbabilityMeasure R := retainedSwap_prob M₀.fst
    Integrable F Γ →
    (∫y,F y ∂Γ)=∫a,∫z,F (fibreMap j a z) ∂
      retainedLower (R.condKernel a ⊗ₘ atSide M₀.condKernel c m a v) (time (gain c) v p) ∂R.fst := by
  intro η c ρ M₀ R m Γ hFin
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE ρ _
  let : IsProbabilityMeasure R := retainedSwap_prob M₀.fst
  have hMeas : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hc : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc₁ : c≤1/128 := by
    change mass (physicalCoeffs _ s)≤1/128
    rw [VisitStackAuxiliaryColumnIdentity.physical_mass]
    exact (retained_mass hGrid _ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  let O := sourceSpareKernel M₀.condKernel (fun _=>c) m p
  let : IsMarkovKernel O := sourceSpareKernel_markov M₀.condKernel measurable_const hMeas p
  let : IsMarkovKernel (sideSpareKernel O) := sideSpareKernel_markov O
  let K := R.condKernel ⊗ₖ sideSpareKernel O
  let G := side ∘ (split (d:=d) j)
  let F₀ := F ∘ (rejoin (d:=d) j)
  have hG : Measurable G := side_measurable.comp (split_cont j).measurable
  have hF₀ : Measurable F₀ := hF.comp (rejoin_measurable j)
  have hΓ := (V0808GainNativeSplitOrigin.selected Λ hGrid ζ H hs E hE hI hSp hShift).2 p hp
  have hLaw : Γ.map G=R.fst ⊗ₘ K := by
    have hComp : Γ.map G=(Γ.map (split j)).map side :=
      (Measure.map_map side_measurable (split_cont j).measurable).symm
    have hSplit : Γ.map (split j)=M₀.fst ⊗ₘ O := hΓ
    exact hComp.trans ((congrArg (fun μ : Measure (S×X)=>μ.map side) hSplit).trans
      (actual_factor M₀.fst O))
  have hFG : F₀ ∘ G = F := funext fun z=>congrArg F (rejoin_side_split j z)
  have hDis := integral_disintegration Γ R.fst K G hG F F₀ hF₀ hFG hLaw hFin
  refine hDis.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun a=>by
    have hK : K a=R.condKernel a ⊗ₘ atSide M₀.condKernel c m a p :=
      compProd_section R.condKernel (sideSpareKernel O) a
    have hLower := V0808GainChronologicalLowerLaw.lower (R.condKernel a)
      M₀.condKernel m hMeas hc hc₁ hp hpv a
    exact congrArg (fun μ : Measure (X×X)=>∫z,F (fibreMap j a z) ∂μ) (hK.trans hLower.symm)

end
end ColdStartV13.V0808GainChronologicalObservedFubini
#assert_standard_axioms ColdStartV13.V0808GainChronologicalObservedFubini.actual
