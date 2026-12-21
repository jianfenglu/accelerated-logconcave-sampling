import ColdStartV13.V0808MixedT4SignedLocalIntegrable
import ColdStartV13.V0808MixedT4FixedNativeFibres
import ColdStartV13.V0808MixedT4SignedNativeSelectedAdjoint

/-! The original lower law is the pushforward of the original high law
and its independent fresh Gaussian. This change of variables is for the
whole tested reference/derivative payoff, not just momentum-score CE. -/
namespace ColdStartV13.V0808MixedT4SignedActualRead
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw side_identify)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (carrier)
open ColdStartV13.V0808MixedHeldOriginalCondExp (lowRead lowRead_measurable)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawScalarTape (High originalHigh)
open ColdStartV13.V0808MixedT4FixedNativeLaws
  (Face facePerm noisePerm sideMeasure side lower_split face_map noise_map)
open ColdStartV13.V0808MixedT4FixedNativeCE (faceRead lowerPayoff)
open ColdStartV13.V0808MixedT4SignedNativeRows (φ row)
open ColdStartV13.V0808MixedT4SignedNativeIPP (dir)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (f)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The only changed coordinate is the literal lower spare observation.
The outer erased side and retained position are kept exactly. -/
def tapeRead (D : Inputs d) (p v : ℝ) : High D×X→High D :=
  (facePerm D).symm ∘ faceRead D p v ∘ noisePerm D

theorem tapeRead_measurable (D : Inputs d) (p v : ℝ) : Measurable (tapeRead D p v) :=
  (facePerm D).symm.measurable.comp
    ((measurable_fst.prodMk ((lowRead_measurable (ouPrecisionClock D.retainedMass v p)).comp measurable_snd)).comp
      (noisePerm D).measurable)

theorem keeps (D : Inputs d) (p v : ℝ) (z : High D×X) : (tapeRead D p v z).1=z.1.1 := by
  rcases z with ⟨⟨⟨x,b⟩,o⟩,g⟩
  rfl

theorem preservation (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (he : D.Chart t E) (rp : D.Factor E p) (rv : D.Factor E v) :
    MeasurePreserving (tapeRead D p v) ((originalHigh D rv).prod (stdGaussian X))
      ((D.fullLaw E p).map (split D.spare)) := by
  let ν := retained D E
  let : IsProbabilityMeasure ν := rv.retainedProb
  let κ := K D rv
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let c := D.retainedMass
  let τ := sideMeasure D ν
  let hi := side D ν κ (absoluteGain c v)
  let lo := side D ν κ (absoluteGain c p)
  let γ := stdGaussian X
  let J := hi.prod (Kernel.const D.Erased γ)
  let ρ := originalHigh D rv
  let μp := (D.fullLaw E p).map (split D.spare)
  let LP := τ ⊗ₘ lo
  have hP : μp=ν ⊗ₘ V0808InitialHeldFromUnitAndHigh.observe κ (absoluteGain c p) := lower_split D rp rv
  have hV : (D.fullLaw E v).map (split D.spare)=ρ := rv.fullSplit
  let : IsProbabilityMeasure ρ := by
    change IsProbabilityMeasure (ν ⊗ₘ V0808InitialHeldFromUnitAndHigh.observe κ (absoluteGain c v))
    infer_instance
  have hLo : MeasurePreserving (facePerm D) μp LP :=
    (face_map D (D.fullLaw E p) ν κ (absoluteGain c p) hP).2
  have hHi : ρ.map (facePerm D)=τ ⊗ₘ hi := by
    rw [←hV]
    exact (face_map D (D.fullLaw E v) ν κ (absoluteGain c v) hV).2.map_eq
  have hNoise : MeasurePreserving (noisePerm D) (ρ.prod γ) (τ ⊗ₘ J) :=
    noise_map D ρ ν κ (absoluteGain c v) hHi
  have hPush : ∀ᵐ b ∂τ,(J b).map (lowRead (ouPrecisionClock c v p))=lo b :=
    (V0808MixedT4FixedNativeFibres.actual D hξ hpaths ht hp hpv E he rp rv).2
  have hFace : MeasurePreserving (faceRead D p v) (τ ⊗ₘ J) LP := by
    refine ⟨measurable_fst.prodMk ((lowRead_measurable (ouPrecisionClock c v p)).comp measurable_snd),?_⟩
    exact V0808MixedT4FixedCEGlue.map_read τ J lo _ (lowRead_measurable _) hPush
  exact (hLo.symm (facePerm D)).comp (hFace.comp hNoise)

/-- The same lower face is the actual high retained erased marginal,
with the native Gaussian-density side measures on its conull carrier. -/
theorem face_fibres (D : Inputs d) {E : D.Ambient≃D.Ambient} {p v : ℝ}
    (rp : D.Factor E p) (rv : D.Factor E v) :
    let ν := retained D E
    let κ := K D rv
    let τ := sideMeasure D ν
    let lo := @side d D ν rv.retainedProb κ (absoluteGain D.retainedMass p)
    (∀ᵐ b ∂τ,peek D.spare ((0:X),b)=0) ∧
      (∀ᵐ b ∂τ,lo b=sideLaw D.spare rp.fullDensity b) := by
  intro ν κ τ lo
  let : IsProbabilityMeasure ν := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  have hL := lower_split D rp rv
  have hF : (D.fullLaw E v).map (face D.spare)=
      τ ⊗ₘ side D ν κ (absoluteGain D.retainedMass v) :=
    (face_map D (D.fullLaw E v) ν κ (absoluteGain D.retainedMass v) rv.fullSplit).1
  have hMarg : (D.fullLaw E v).map (fun y=>(face D.spare y).1)=τ := by
    change (D.fullLaw E v).map (Prod.fst ∘ face D.spare)=τ
    rw [←Measure.map_map measurable_fst (V0808InitialHeldSideHaar.face_meas D.spare),hF]
    exact Measure.fst_compProd _ _
  refine ⟨hMarg ▸ carrier D.spare (D.fullLaw E v),?_⟩
  obtain ⟨C,b,hC,hb,hBd⟩ := rp.fullUpper
  exact side_identify D.spare (D.fullLaw E p) ν rp.fullDensity rp.fullSmooth.continuous
    rp.fullPos hC hb hBd rp.fullLaw κ (absoluteGain D.retainedMass p) hL

end
end ColdStartV13.V0808MixedT4SignedActualRead
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedActualRead.keeps
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedActualRead.preservation
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedActualRead.face_fibres
