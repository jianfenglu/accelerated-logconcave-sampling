import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.V0808MixedHeldScheduledOU
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! The actual lower native row density is the physical conditional density.
This stage works one p at a time on the common genuine retained
(position, erased-array) law; it does not switch to a different x law. -/
namespace ColdStartV13.V0808MixedT4PhysicalLower
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalMomentumLaw physicalNoiseVariance physical_law_is_absolute_observation physical_noise_lower scaledPrior)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare row_data)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldScheduledOU (density_unique)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

def retained (D : Inputs d) (E : D.Ambient≃D.Ambient) : Measure (X×D.Erased) :=
  ((D.unitLaw E).map (split D.spare)).fst

def K (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ} (rv : D.Factor E v) :
    Kernel (X×D.Erased) X := unitSpare D.spare rv.unitDensity

def loLog (D : Inputs d) (t : ℝ) (f : D.Ambient→ℝ) (b : D.Erased) (z : S) : ℝ :=
  Real.log (normalized D.spare f b z)+D.heatField t b z.1-Real.log (stdDensity z.2)

def spareDensity (D : Inputs d) (κ : Kernel (X×D.Erased) X) (p : ℝ)
    (r : X×D.Erased) (o : X) : ℝ :=
  density (scaledPrior (κ r) D.retainedMass p) (physicalNoiseVariance D.retainedMass p) o

private theorem uniqHaar (f g : X→ℝ) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ o,0≤f o) (h₂ : ∀ o,0≤g o) (h : densityLaw volume f=densityLaw volume g) :
    f=g := by
  have ha : (fun o=>ENNReal.ofReal (f o)) =ᵐ[volume] (fun o=>ENNReal.ofReal (g o)) :=
    (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
      hg.measurable.ennreal_ofReal.aemeasurable).mp h
  exact Measure.eq_of_ae_eq (ha.mono (fun o ho=>by
    simpa only [ENNReal.toReal_ofReal (h₁ o),ENNReal.toReal_ofReal (h₂ o)] using
      congrArg ENNReal.toReal ho)) hf hg

theorem section_density (D : Inputs d) {E : D.Ambient≃D.Ambient} {p v : ℝ}
    (rp : D.Factor E p) (rv : D.Factor E v) (hp : 10≤p)
    (hc : 0≤D.retainedMass) (hc' : D.retainedMass≤1/128) :
    ∀ᵐ r ∂retained D E,∀ o,
      rp.fullDensity (restore D.spare (r.2,(r.1,o))) /
        row D.spare r.2 rp.fullDensity r.1 =
      spareDensity D (K D rv) p r o := by
  let ν := retained D E
  let κ := K D rv
  let f := rp.fullDensity
  let Γ := D.fullLaw E p
  let β := absoluteGain D.retainedMass p
  let : IsProbabilityMeasure ν := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  have hΓsplit : Γ.map (split D.spare)=ν ⊗ₘ observe κ β := by
    have hUnit := density_unique rp.unitDensity rv.unitDensity rp.unitSmooth.continuous
      rv.unitSmooth.continuous (fun z=>(rp.unitPos z).le) (fun z=>(rv.unitPos z).le)
      (rp.unitLaw.symm.trans rv.unitLaw)
    change (D.fullLaw E p).map (split D.spare) = ((D.unitLaw E).map (split D.spare)).fst ⊗ₘ
      observe (unitSpare D.spare rv.unitDensity) (absoluteGain D.retainedMass p)
    rw [←hUnit]
    exact rp.fullSplit
  have mSplit : Measurable (split (d:=d) D.spare) := by
    unfold split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
    fun_prop
  have hΓmap : IsProbabilityMeasure (Γ.map (split D.spare)) := by
    rw [hΓsplit]
    infer_instance
  let : IsProbabilityMeasure Γ :=
    (Measure.isProbabilityMeasure_map_iff mSplit.aemeasurable).1 hΓmap
  obtain ⟨C,b,hC,hb,hEnv⟩ := rp.fullUpper
  have hFullP : IsProbabilityMeasure (densityLaw (vol d (D.count+1)) f) :=
    rp.fullLaw ▸ (inferInstance : IsProbabilityMeasure Γ)
  obtain ⟨_,hLMarkov,hSplit₂⟩ := V0808InitialHeldUnitSplit.actual D.spare f
    rp.fullSmooth.continuous rp.fullPos hC hb hEnv hFullP
  change (densityLaw (vol d (D.count+1)) f).map (split D.spare) =
    ((densityLaw (vol d (D.count+1)) f).map (split D.spare)).fst ⊗ₘ unitSpare D.spare f at hSplit₂
  have hFull : Γ=densityLaw (vol d (D.count+1)) f := rp.fullLaw
  rw [←hFull,hΓsplit,Measure.fst_compProd] at hSplit₂
  let : IsMarkovKernel (unitSpare D.spare f) := hLMarkov
  let η := Γ.map (split D.spare)
  let : IsProbabilityMeasure η := hΓmap
  have hFst : η.fst=ν := by
    change (Γ.map (split D.spare)).fst=ν
    rw [hΓsplit,Measure.fst_compProd]
  have hηHi : η=η.fst ⊗ₘ observe κ β := by
    rw [hFst]
    exact hΓsplit
  have hηLo : η=η.fst ⊗ₘ unitSpare D.spare f := by
    rw [hFst]
    exact hΓsplit.trans hSplit₂
  have hKhi := eq_condKernel_of_measure_eq_compProd (observe κ β) hηHi
  have hKlo := eq_condKernel_of_measure_eq_compProd (unitSpare D.spare f) hηLo
  have hPost : ∀ᵐ r ∂ν,observe κ β r=unitSpare D.spare f r := by
    rw [hFst] at hKhi hKlo
    filter_upwards [hKhi,hKlo] with r h₁ h₂
    exact h₁.trans h₂.symm
  have hNoise : 0<physicalNoiseVariance D.retainedMass p :=
    (show 0<1/(2*p) by positivity).trans_le (physical_noise_lower hc hc' hp)
  filter_upwards [hPost] with r hr
  let g : X→ℝ := fun o=>f (restore D.spare (r.2,(r.1,o)))/row D.spare r.2 f r.1
  have hRatioPos (o : X) : 0<g o :=
    div_pos (rp.fullPos _) (row_data D.spare f rp.fullSmooth.continuous
      rp.fullPos hC hb hEnv r.2 r.1).2
  have hRestore : Continuous (fun o : X=>restore D.spare (r.2,(r.1,o))) := by
    change Continuous (fun o : X=>(r.1,r.2+rootLift D.spare o))
    exact continuous_const.prodMk
      (continuous_const.add (rootLift (d:=d) D.spare).continuous)
  have hg : Continuous g := (rp.fullSmooth.continuous.comp hRestore).div_const _
  have hLaw₁ : unitSpare D.spare f r=densityLaw volume g :=
    (V0808InitialHeldUnitRows.actual D.spare f rp.fullSmooth.continuous
      rp.fullPos hC hb hEnv).2 r.2 r.1
  let M := scaledPrior (κ r) D.retainedMass p
  have hm : Measurable (fun u : X=>absoluteGain D.retainedMass p • u) := by fun_prop
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hDensity := gaussian_density_contDiff_pos M hNoise
  have hLaw₂ : observe κ β r=densityLaw volume (spareDensity D κ p r) := by
    have hObs : physicalMomentumLaw (κ r) D.retainedMass p=
        RetainedWarmLikelihood.retainedLaw (κ r) β :=
      physical_law_is_absolute_observation (κ r) D.retainedMass p
    rw [observe_apply,←hObs]
    exact HeatTail.heatLaw_eq_densityLaw M hNoise
  exact congrFun (uniqHaar g (spareDensity D κ p r) hg hDensity.1.continuous
    (fun o=>(hRatioPos o).le) (fun o=>(hDensity.2 o).le)
    (hLaw₁.symm.trans (hr.symm.trans hLaw₂)))

end
end ColdStartV13.V0808MixedT4PhysicalLower
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalLower.section_density
