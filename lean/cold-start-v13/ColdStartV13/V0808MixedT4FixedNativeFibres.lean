import ColdStartV13.V0808MixedT4FixedNativeLaws
import ColdStartV13.V0808InitialHeldScheduledCETape

/-! Instantiate the native side conditional expectation on the two exact
retained kernels. This does not perform or test any scalar pairing. -/
namespace ColdStartV13.V0808MixedT4FixedNativeFibres
open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldScheduledCETape (OnOriginalTape with_factors)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808MixedHeldOriginalCondExp (lowRead)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw side_identify)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4FixedNativeLaws (sideMeasure side lower_split)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p v : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (rp : D.Factor E p) (rv : D.Factor E v) :
    let ν := retained D E
    let κ := K D rv
    let τ := sideMeasure D ν
    let hi := @side d D ν rv.retainedProb κ (absoluteGain D.retainedMass v)
    let lo := @side d D ν rv.retainedProb κ (absoluteGain D.retainedMass p)
    let J := hi.prod (Kernel.const D.Erased (stdGaussian X))
    let r := lowRead (d:=d) (ouPrecisionClock D.retainedMass v p)
    (∀ᵐ a ∂τ,(fun z=>D.highFaceMark t rp.fullDensity (a,r z)) =ᵐ[J a]
      (J a)[fun z=>D.highFaceMark t rv.fullDensity (a,z.1) |
        (inferInstance : MeasurableSpace S).comap r]) ∧
    (∀ᵐ a ∂τ,(J a).map r=lo a) := by
  intro ν κ τ hi lo J r
  let : IsProbabilityMeasure ν := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : IsMarkovKernel hi :=
    @V0808MixedT4FixedNativeLaws.side_markov d D ν rv.retainedProb κ rv.unitSpareMarkov
      (absoluteGain D.retainedMass v)
  have hSplitP : (D.fullLaw E p).map (split D.spare)=
      ν ⊗ₘ observe κ (absoluteGain D.retainedMass p) := lower_split D rp rv
  have hSplitV : (D.fullLaw E v).map (split D.spare)=
      ν ⊗ₘ observe κ (absoluteGain D.retainedMass v) := rv.fullSplit
  obtain ⟨Cp,bp,hCp,hbp,hEp⟩ := rp.fullUpper
  obtain ⟨Cv,bv,hCv,hbv,hEv⟩ := rv.fullUpper
  have hLo : ∀ᵐ a ∂τ,lo a=sideLaw D.spare rp.fullDensity a :=
    side_identify D.spare (D.fullLaw E p) ν rp.fullDensity rp.fullSmooth.continuous
      rp.fullPos hCp hbp hEp rp.fullLaw κ (absoluteGain D.retainedMass p) hSplitP
  have hHi : ∀ᵐ a ∂τ,hi a=sideLaw D.spare rv.fullDensity a :=
    side_identify D.spare (D.fullLaw E v) ν rv.fullDensity rv.fullSmooth.continuous
      rv.fullPos hCv hbv hEv rv.fullLaw κ (absoluteGain D.retainedMass v) hSplitV
  have hTape₀ := with_factors D hξ hpaths ht hp hpv E he rp rv
  unfold OnOriginalTape at hTape₀
  have hTape := hTape₀.2
  rw [rv.sideMarginal] at hTape
  have hJ (a : D.Erased) : J a=(hi a).prod (stdGaussian X) := by
    unfold J
    rw [Kernel.prod_apply,Kernel.const_apply]
  constructor
  · filter_upwards [hTape,hHi] with a ha hv
    have hSame : J a=(sideLaw D.spare rv.fullDensity a).prod (stdGaussian X) := by
      rw [hJ,hv]
    rw [hSame]
    exact ha.2.2.2.2.2.2.2.1.symm
  · filter_upwards [hTape,hHi,hLo] with a ha hv hp'
    rw [hJ,hv,hp']
    exact ha.2.2.1.map_eq

end
end ColdStartV13.V0808MixedT4FixedNativeFibres
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeFibres.actual
