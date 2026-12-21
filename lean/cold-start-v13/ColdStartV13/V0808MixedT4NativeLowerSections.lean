import ColdStartV13.V0808MixedT4ContinuousSectionSwap
import ColdStartV13.V0808MixedT4PhysicalConditionalBorel
import ColdStartV13.V0808MixedT4LowerRowLaw
import ColdStartV13.V0808MixedT4NativeDensity
import Mathlib.Topology.Bases

/-! Continuous spare readouts on the original lower chart, with both
the Haar density and physical representation on one retained law. -/
namespace ColdStartV13.V0808MixedT4NativeLowerSections
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalNoiseVariance scaledPrior physical_noise_lower)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialHeldSideHaar (restore restore_meas rootLift)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained spareDensity section_density)
open ColdStartV13.V0808MixedT4NativeQ (f joint_f original_f)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
abbrev Retained (D : Inputs d) := X×D.Erased

def rawRow (D : Inputs d) (E : D.Ambient≃D.Ambient) (q : ℝ×(Retained D)) (o : X) : ℝ :=
  f D E q.1 (restore D.spare (q.2.2,(q.2.1,o)))

def lower (D : Inputs d) (E : D.Ambient≃D.Ambient) (q : ℝ×(Retained D)) (o : X) : ℝ :=
  rawRow D E q o/(∫ y,rawRow D E q y ∂volume)

def physical (D : Inputs d) (κ : Kernel (Retained D) X) (q : ℝ×(Retained D)) (o : X) : ℝ :=
  spareDensity D κ q.1 q.2 o

theorem lower_meas (D : Inputs d) (hξ : 0<D.ξ) (E : D.Ambient≃D.Ambient)
    (hEi : ContDiff ℝ 3 E.symm) : Measurable (Function.uncurry (lower D E)) := by
  let A := ℝ×(Retained D)
  let read : A×X→D.Ambient := fun z=>restore D.spare (z.1.2.2,(z.1.2.1,z.2))
  have hRead : Measurable read := (restore_meas D.spare).comp
    (measurable_fst.snd.snd.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
  have hF : Measurable (Function.uncurry (rawRow D E)) :=
    (joint_f D hξ E hEi).comp (measurable_fst.fst.prodMk hRead)
  let norm : A→ℝ := fun q=>∫ z,rawRow D E q z ∂volume
  have hN : Measurable norm :=
    (hF.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure X))).measurable
  change Measurable (fun z : A×X=>rawRow D E z.1 z.2/norm z.1)
  exact hF.div (hN.comp measurable_fst)

theorem physical_meas (D : Inputs d) (κ : Kernel (Retained D) X) [IsMarkovKernel κ] :
    Measurable (Function.uncurry (physical D κ)) := by
  let R := Retained D
  let A := (ℝ×R)×X
  let L : A→R×(ℝ×X) := fun q=>(q.1.2,(q.1.1,q.2))
  have hL : Measurable L :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
  let c : ℝ := D.retainedMass
  let H : (R×(ℝ×X))→ℝ := fun q=>
    density (scaledPrior (κ q.1) c q.2.1) (physicalNoiseVariance c q.2.1) q.2.2
  have hH : Measurable H :=
    V0808MixedT4PhysicalBorel.conditional_density (R:=R) (d:=d) κ c
  have hEq : Function.uncurry (physical D κ)=H ∘ L := by
    funext q
    rfl
  rw [hEq]
  exact hH.comp hL

theorem pinned_factor (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) :
    ∃ rp : D.Factor E p,rp.fullDensity=f D E p := by
  obtain ⟨rp⟩ := V0808InitialHeldScheduledUpper.native_factor D.C D.depth hξ D.hist
    D.step D.H D.nw D.time D.g₁ D.g₂ D.paths hpaths ht hp D.reduction
    (fun i=>(D.reduction_bounds i).1) (fun i=>(D.reduction_bounds i).2) E he
  exact ⟨rp,original_f D hξ hpaths hp E hE hEi rp⟩

theorem lower_read (D : Inputs d) {E : D.Ambient≃D.Ambient} {p : ℝ}
    (rp : D.Factor E p) (hf : rp.fullDensity=f D E p) (r : (Retained D)) (o : X) :
    lower D E (p,r) o =
      rp.fullDensity (restore D.spare (r.2,(r.1,o))) / row D.spare r.2 rp.fullDensity r.1 := by
  unfold lower rawRow
  rw [hf]
  rfl

theorem lower_continuous (D : Inputs d) {E : D.Ambient≃D.Ambient} {p : ℝ}
    (rp : D.Factor E p) (hf : rp.fullDensity=f D E p) (r : (Retained D)) :
    Continuous (lower D E (p,r)) := by
  have hR : Continuous (fun o : X=>restore D.spare (r.2,(r.1,o))) := by
    change Continuous (fun o : X=>(r.1,r.2+rootLift D.spare o))
    exact continuous_const.prodMk (continuous_const.add (rootLift (d:=d) D.spare).continuous)
  rw [funext (lower_read D rp hf r)]
  exact (rp.fullSmooth.continuous.comp hR).div_const _

theorem physical_continuous (D : Inputs d) (κ : Kernel (Retained D) X) [IsMarkovKernel κ]
    {p : ℝ} (hN : 0<physicalNoiseVariance D.retainedMass p) (r : (Retained D)) :
    Continuous (physical D κ (p,r)) := by
  let ν := scaledPrior (κ r) D.retainedMass p
  have hm : Measurable (fun z : X=>absoluteGain D.retainedMass p • z) := by fun_prop
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h := (gaussian_density_contDiff_pos ν hN).1.continuous
  exact h

theorem on_original_sections (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (hc : 0≤D.retainedMass) (hc' : D.retainedMass≤1/128) :
    ∀ᵐ r ∂retained D E,∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),∀ o,
      lower D E (p,r) o=physical D (K D rv) (p,r) o := by
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  let τ := retained D E
  let κ := K D rv
  let : IsProbabilityMeasure τ := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let u : ℕ→X := TopologicalSpace.denseSeq X
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq X
  have hEq : ∀ᵐ p ∂ρ,∀ᵐ r ∂τ,∀ o,lower D E (p,r) o=physical D κ (p,r) o := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    obtain ⟨rp,hf⟩ := pinned_factor D hξ hpaths ht (ha.trans hp.1) E he hE hEi
    filter_upwards [section_density D rp rv (ha.trans hp.1) hc hc'] with r hr
    exact fun o=>(lower_read D rp hf r o).trans (hr o)
  have hCont : ∀ᵐ p ∂ρ,∀ r,Continuous (lower D E (p,r)) ∧ Continuous (physical D κ (p,r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have hp0 := ha.trans hp.1
    have hpP : 0<p := by linarith
    obtain ⟨rp,hf⟩ := pinned_factor D hξ hpaths ht hp0 E he hE hEi
    have hN : 0<physicalNoiseVariance D.retainedMass p :=
      (show 0<1/(2*p) by positivity).trans_le (physical_noise_lower hc hc' hp0)
    exact fun r=>⟨lower_continuous D rp hf r,physical_continuous D κ hN r⟩
  exact @V0808MixedT4ContinuousSectionSwap.sections ℝ (Retained D) (Space d)
    (inferInstance : MeasurableSpace ℝ) (inferInstance : MeasurableSpace (Retained D))
    (inferInstance : MeasurableSpace (Space d)) (inferInstance : TopologicalSpace (Space d))
    ρ (inferInstance : SFinite ρ) τ (inferInstance : SFinite τ)
    (lower D E) (physical D κ) (lower_meas D hξ E hEi) (physical_meas D κ) u hu hEq hCont

end
end ColdStartV13.V0808MixedT4NativeLowerSections
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeLowerSections.lower_meas
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeLowerSections.pinned_factor
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeLowerSections.on_original_sections
