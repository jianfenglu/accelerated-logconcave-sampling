import ColdStartV13.V0808MixedHeldNormalizedScheduledJet
import ColdStartV13.V0808MixedHeldNativeOUTriple

/-! The original normalized Haar side law evolves from high to low under
the physical OU clock. Its outer marginal is the original erased array,
and the position coordinate is unchanged in the inner transition. -/
namespace ColdStartV13.V0808MixedHeldNormalizedSideLaw
open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedHeldNativeOUTriple (triple dropHigh channel)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => X×X
local notation "Y" => State d n
local notation "V" => (volume : Measure X)

theorem observe_section (κ : Kernel Y X) [IsMarkovKernel κ] (b : ℝ) (a : A) (x : X) :
    swapSpare (observe κ b) (a,x)=observe (Kernel.sectR (swapSpare κ) a) b x := by
  change observe κ b (x,a)=observe (Kernel.sectR (swapSpare κ) a) b x
  rw [observe_apply,observe_apply]
  rfl

def sideKernel (R : Measure (A×X)) [IsFiniteMeasure R] (κ : Kernel Y X) (b : ℝ) : Kernel A S :=
  R.condKernel ⊗ₖ swapSpare (observe κ b)

instance sideKernel_markov (R : Measure (A×X)) [IsProbabilityMeasure R]
    (κ : Kernel Y X) [IsMarkovKernel κ] (b : ℝ) :
    IsMarkovKernel (sideKernel R κ b) := by
  unfold sideKernel
  infer_instance

theorem sectional (R : Measure (A×X)) [IsProbabilityMeasure R]
    (κ : Kernel Y X) [IsMarkovKernel κ] (b : ℝ) (a : A) :
    sideKernel R κ b a=R.condKernel a ⊗ₘ observe (Kernel.sectR (swapSpare κ) a) b := by
  unfold sideKernel
  ext U hU
  rw [Kernel.compProd_apply hU,Measure.compProd_apply hU]
  exact lintegral_congr (fun x=>by rw [observe_section κ b a x])

theorem fibre_step (R : Measure (A×X)) [IsProbabilityMeasure R]
    (κ : Kernel Y X) [IsMarkovKernel κ] {c p v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128)
    (hp : 10≤p) (hpv : p≤v) (hs : 0<ouPrecisionClock c v p) (a : A) :
    let hi := sideKernel R κ (absoluteGain c v) a
    let lo := sideKernel R κ (absoluteGain c p) a
    (((hi.prod (stdGaussian X)).map (triple (ouPrecisionClock c v p))).map dropHigh)=lo := by
  intro hi lo
  change (((sideKernel R κ (absoluteGain c v) a).prod (stdGaussian X)).map
    (triple (ouPrecisionClock c v p))).map dropHigh=sideKernel R κ (absoluteGain c p) a
  rw [V0808MixedHeldNativeOUTriple.actual,
    sectional R κ (absoluteGain c v) a,sectional R κ (absoluteGain c p) a]
  exact V0808MixedHeldNativeOUTriple.shared (R.condKernel a)
    (Kernel.sectR (swapSpare κ) a) hc₀ hc₁ hp hpv hs

def sideLaw (j : Fin n) (f : Y→ℝ) (a : A) : Measure S :=
  densityLaw ((V).prod V) (normalized j f a)

theorem side_identify (j : Fin n) (Γ ν : Measure Y) [IsProbabilityMeasure ν]
    (f : Y→ℝ) (hf : Continuous f) (hPos : ∀z,0<f z)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hEnv : ∀z,f z≤C*Real.exp (-b*‖z‖^2))
    (hLaw : Γ=densityLaw (vol d n) f) (κ : Kernel Y X) [IsMarkovKernel κ] (β : ℝ)
    (hSplit : Γ.map (split j)=ν ⊗ₘ observe κ β) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst,sideKernel R κ β a=sideLaw j f a := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  have hFace : (densityLaw (vol d n) f).map (face j)=R.fst ⊗ₘ sideKernel R κ β := by
    rw [←hLaw]
    change Γ.map (face j)=R.fst ⊗ₘ (R.condKernel ⊗ₖ swapSpare (observe κ β))
    exact V0808InitialHeldSideFactor.actual j Γ ν (observe κ β) hSplit
  have hMass (a : A) := V0808InitialHeldSideMass.actual j f hf hPos hC hb hEnv a
  exact V0808InitialHeldSideDensity.actual j f hf.measurable hPos
    (fun a=>(hMass a).1) (fun a=>(hMass a).2) R.fst (sideKernel R κ β) hFace

/-- Both conditionals are those of the actual chosen scheduled records.
The high and low records use the same unit input, hence the same true
retained position kernel. No upper or lower conditional is reselected. -/
theorem actual (j : Fin n) (Γ₁ Γp Γv : Measure Y) {c p v : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (hpv : p≤v)
    (hs : 0<ouPrecisionClock c v p)
    (rp : NativeFactor j (absoluteGain c p) Γ₁ Γp)
    (rv : NativeFactor j (absoluteGain c v) Γ₁ Γv) :
    ∀ᵐ a ∂Γv.map (fun z=>(face j z).1),
      let hi := sideLaw j rv.fullDensity a
      let lo := sideLaw j rp.fullDensity a
      IsProbabilityMeasure hi ∧ IsProbabilityMeasure lo ∧
        (((hi.prod (stdGaussian X)).map (triple (ouPrecisionClock c v p))).map dropHigh)=lo := by
  let ν := (Γ₁.map (split j)).fst
  let R := retainedSwap ν
  let κ := unitSpare j rp.unitDensity
  let : IsProbabilityMeasure ν := rp.retainedProb
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel κ := rp.unitSpareMarkov
  have hUnit : rp.unitDensity=rv.unitDensity := V0808MixedHeldScheduledOU.density_unique _ _
    rp.unitSmooth.continuous rv.unitSmooth.continuous
    (fun y=>(rp.unitPos y).le) (fun y=>(rv.unitPos y).le) (rp.unitLaw.symm.trans rv.unitLaw)
  have hSplit₀ : Γp.map (split j)=ν ⊗ₘ observe κ (absoluteGain c p) := rp.fullSplit
  have hSplit₁ : Γv.map (split j)=ν ⊗ₘ observe κ (absoluteGain c v) := by
    change Γv.map (split j)=ν ⊗ₘ observe (unitSpare j rp.unitDensity) (absoluteGain c v)
    rw [hUnit]
    exact rv.fullSplit
  obtain ⟨Cp,bp,hCp,hbp,hEp⟩ := rp.fullUpper
  obtain ⟨Cv,bv,hCv,hbv,hEv⟩ := rv.fullUpper
  have hLo := side_identify j Γp ν rp.fullDensity rp.fullSmooth.continuous rp.fullPos
    hCp hbp hEp rp.fullLaw κ (absoluteGain c p) hSplit₀
  have hHi := side_identify j Γv ν rv.fullDensity rv.fullSmooth.continuous rv.fullPos
    hCv hbv hEv rv.fullLaw κ (absoluteGain c v) hSplit₁
  rw [rv.sideMarginal]
  filter_upwards [hHi,hLo] with a hV hP
  have hVprob : IsProbabilityMeasure (sideLaw j rv.fullDensity a) := by
    rw [←hV]
    infer_instance
  have hPprob : IsProbabilityMeasure (sideLaw j rp.fullDensity a) := by
    rw [←hP]
    infer_instance
  refine ⟨hVprob,hPprob,?_⟩
  rw [←hV,←hP]
  exact fibre_step R κ hc₀ hc₁ hp hpv hs a

end
end ColdStartV13.V0808MixedHeldNormalizedSideLaw
#assert_standard_axioms ColdStartV13.V0808MixedHeldNormalizedSideLaw.actual
#print axioms ColdStartV13.V0808MixedHeldNormalizedSideLaw.actual
