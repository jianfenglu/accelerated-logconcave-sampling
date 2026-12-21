import ColdStartV13.V0808MixedT4FixedNativeFibres
import ColdStartV13.V0808MixedT4NativeLowerBlockTape

/-! Same-law native signed pairing at one precision on the original lower
law. The native map, fibre CE, and high raw scalar each have separate
typed interfaces. -/
namespace ColdStartV13.V0808MixedT4FixedNativeCE
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalMomentumPotential)
open ColdStartV13.VisitMomentumForm (qCoordinates)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPhysicalMomentumMatrix
  (absoluteGain_measurable physicalStd physicalStd_measurable fibreQ_is_actual)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs face_integrable)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808MixedHeldOriginalCondExp (lowRead lowRead_measurable)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained loLog section_has_block)
open ColdStartV13.V0808MixedT4NativeQ (f w retained_mass_bounds)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret High originalHigh highU payoff)
open ColdStartV13.V0808MixedT4RawMatrixFourth (rawBlock)
open ColdStartV13.V0808MixedT4RawMatrixTape (tapeBlock)
open ColdStartV13.V0808MixedT4FixedCEGlue (map_read)
open ColdStartV13.V0808MixedT4FixedNativeLaws (Face facePerm noisePerm sideMeasure side lower_split face_map noise_map)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "Mat" => EuclideanSpace ℝ (Fin d×Fin d)
abbrev Noise (D : Inputs d) := D.Erased×(S×X)

def test (D : Inputs d) (A : Ret D→X) (G : Face D→Op) (z : Face D) : X→L[ℝ]ℝ :=
  innerSL ℝ ((G z).adjoint (A (z.2.1,z.1)))

def lowerPayoff (D : Inputs d) (E : D.Ambient≃D.Ambient) (t p : ℝ)
    (A : Ret D→X) (z : High D) : ℝ :=
  inner ℝ (A z.1) (momentumBlock (w D E t z.1.2 p) (z.1.1,z.2)
    (D.highFaceMark t (f D E p) (facePerm D z)))

def lowerQ (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (p : ℝ) (z : Face D) : Op :=
  rawBlock ((K D rv) (z.2.1,z.1)) D.retainedMass p z.2.2

def upperScore (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (t : ℝ) (z : Noise D) : X :=
  D.highFaceMark t rv.fullDensity (z.1,z.2.1)

def faceRead (D : Inputs d) (p v : ℝ) (z : Noise D) : Face D :=
  (z.1,lowRead (ouPrecisionClock D.retainedMass v p) z.2)

theorem test_meas (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (p : ℝ) (A : Ret D→X) (mA : Measurable A) :
    StronglyMeasurable (test D A (lowerQ D rv p)) := by
  let c := D.retainedMass
  let κ := K D rv
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  let Q : Ret D×(ℝ×X)→Mat := fun q=>
    VisitGaussianFibreClock.fibreQ (κ q.1) (absoluteGain c) (physicalStd c) q.2
  have hQ : Measurable Q :=
    V0808MixedT4PhysicalBorel.matrix (R:=Ret D) (P:=ℝ) (d:=d) κ
      (absoluteGain_measurable c) (physicalStd_measurable c)
  let addr : Face D→Ret D := fun z=>(z.2.1,z.1)
  have hAddr : Measurable addr := measurable_snd.fst.prodMk measurable_fst
  let read : Face D→Ret D×(ℝ×X) := fun z=>(addr z,(p,z.2.2))
  have hRead : Measurable read :=
    hAddr.prodMk (measurable_const.prodMk measurable_snd.snd)
  let T : Mat→L[ℝ]Op := toOperator (I:=Fin d)
  have hG : Measurable (lowerQ D rv p) := by
    change Measurable (T ∘ Q ∘ read)
    exact T.continuous.measurable.comp (hQ.comp hRead)
  have hA : Measurable (A ∘ addr) := mA.comp hAddr
  let Ip : X→X→L[ℝ]ℝ := innerSL ℝ
  have hIp : Continuous Ip := (innerSL ℝ).continuous
  let C : X×Op→X→L[ℝ]ℝ := fun z=>(Ip z.1).comp z.2
  have hC : Continuous C := (hIp.comp continuous_fst).clm_comp continuous_snd
  have he : test D A (lowerQ D rv p) =
      fun z=>C (A (addr z),lowerQ D rv p z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro x
    exact adjoint_inner_left (lowerQ D rv p z) x (A (addr z))
  rw [he]
  exact hC.comp_stronglyMeasurable (hA.stronglyMeasurable.prodMk hG.stronglyMeasurable)

theorem mark_cont (D : Inputs d) {E : D.Ambient≃D.Ambient} {p t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rp : D.Factor E p) :
    Continuous (D.highFaceMark t rp.fullDensity) := by
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hErr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  exact V0808MixedHeldCanonicalToFace.face_mark_continuous D.spare rp.fullDensity
    (rp.fullSmooth.of_le (by norm_num)) rp.fullPos rp.sideMassPos D.reference hErr t D.rootMap

theorem raw_point (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p v : ℝ}
    (rv : D.Factor E v) (A : Ret D→X) (z : High D×X) :
    test D A (lowerQ D rv p) (faceRead D p v (noisePerm D z)) (upperScore D rv t (noisePerm D z))=
      payoff D t rv A (fun _=>1) (p,z) := by
  unfold payoff
  rw [one_mul]
  change inner ℝ ((tapeBlock (K D rv) D.retainedMass v (p,z)).adjoint (A z.1.1)) (highU D t rv z.1)=
    inner ℝ (A z.1.1) (tapeBlock (K D rv) D.retainedMass v (p,z) (highU D t rv z.1))
  exact adjoint_inner_left _ _ _

theorem upper_transport (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p v : ℝ}
    (rv : D.Factor E v) (A : Ret D→X) (μ : Measure (Noise D))
    (hPres : MeasurePreserving (noisePerm D) ((originalHigh D rv).prod (stdGaussian X)) μ)
    (hC : Continuous (D.highFaceMark t rv.fullDensity))
    (hIU : Integrable (D.highFaceMark t rv.fullDensity) ((originalHigh D rv).map (facePerm D)))
    (hRaw : Integrable (fun z : High D×X=>payoff D t rv A (fun _=>1) (p,z))
      ((originalHigh D rv).prod (stdGaussian X))) :
    Integrable (upperScore D rv t) μ ∧
    Integrable (fun z=>test D A (lowerQ D rv p) (faceRead D p v z) (upperScore D rv t z)) μ := by
  have hF := (integrable_map_measure hC.stronglyMeasurable.aestronglyMeasurable
    (facePerm D).measurable.aemeasurable).1 hIU
  refine ⟨(hPres.integrable_comp_emb (noisePerm D).measurableEmbedding).1
      (hF.comp_fst (stdGaussian X)),?_⟩
  exact (hPres.integrable_comp_emb (noisePerm D).measurableEmbedding).1
    (hRaw.congr (ae_of_all _ fun z=>(raw_point D (t:=t) (p:=p) rv A z).symm))

theorem lower_match (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (rp : D.Factor E p) (rv : D.Factor E v)
    (hf : rp.fullDensity=f D E p) (A : Ret D→X) :
    let μp := (D.fullLaw E p).map (split D.spare)
    (fun z=>test D A (lowerQ D rv p) (facePerm D z)
       (D.highFaceMark t rp.fullDensity (facePerm D z))) =ᵐ[μp] lowerPayoff D E t p A := by
  intro μp
  let ν := retained D E
  let κ := K D rv
  let c := D.retainedMass
  let : IsProbabilityMeasure ν := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  have hSplit : μp=ν ⊗ₘ observe κ (absoluteGain c p) := lower_split D rp rv
  have hFst : μp.map Prod.fst=ν := by
    rw [hSplit]
    exact Measure.fst_compProd _ _
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  let P := fun q : Ret D=>∀ o,
    momentumBlock (momScore (loLog D t rp.fullDensity q.2)) (q.1,o)=
      toOperator (qCoordinates (physicalMomentumPotential (κ q) c p) o)
  have hNative : ∀ᵐ q ∂ν,P q := section_has_block D rp rv hp hc hc' ht
  have hNativeMapped : ∀ᵐ q ∂μp.map Prod.fst,P q := by
    rw [hFst]
    exact hNative
  have hAt := ae_of_ae_map (μ:=μp) measurable_fst.aemeasurable hNativeMapped
  filter_upwards [hAt] with z hz
  have hOp : momentumBlock (momScore (loLog D t rp.fullDensity z.1.2)) (z.1.1,z.2)=
      toOperator (qCoordinates (physicalMomentumPotential (κ z.1) c p) z.2) := hz z.2
  change inner ℝ ((rawBlock (κ z.1) c p z.2).adjoint (A z.1))
    (D.highFaceMark t rp.fullDensity (facePerm D z))=lowerPayoff D E t p A z
  rw [adjoint_inner_left,rawBlock,fibreQ_is_actual (κ z.1) hc hc' hp,←hOp]
  simp only [lowerPayoff, w, ←hf]

theorem fixed (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (rp : D.Factor E p) (rv : D.Factor E v) (hf : rp.fullDensity=f D E p)
    (A : Ret D→X) (mA : Measurable A)
    (hRaw : Integrable (fun z : High D×X=>payoff D t rv A (fun _=>1) (p,z))
      ((originalHigh D rv).prod (stdGaussian X))) :
    let μp := (D.fullLaw E p).map (split D.spare)
    Integrable (lowerPayoff D E t p A) μp ∧
      (∫ z,lowerPayoff D E t p A z ∂μp)=
        ∫ z : High D×X,payoff D t rv A (fun _=>1) (p,z)
           ∂(originalHigh D rv).prod (stdGaussian X) := by
  intro μp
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
  let μ := τ ⊗ₘ J
  let lv := τ ⊗ₘ lo
  let r := lowRead (d:=d) (ouPrecisionClock c v p)
  let H := faceRead D p v
  let u := D.highFaceMark t rp.fullDensity
  let B := test D A (lowerQ D rv p)
  let F := upperScore D rv t
  let : IsProbabilityMeasure (originalHigh D rv) := by
    change IsProbabilityMeasure (ν ⊗ₘ observe κ (absoluteGain c v))
    infer_instance
  have hPV : (D.fullLaw E v).map (split D.spare)=originalHigh D rv := rv.fullSplit
  have hV : (D.fullLaw E v).map (split D.spare)=ν ⊗ₘ observe κ (absoluteGain c v) := hPV
  have hP : μp=ν ⊗ₘ observe κ (absoluteGain c p) := lower_split D rp rv
  have hLo : MeasurePreserving (facePerm D) μp lv :=
    (face_map D (D.fullLaw E p) ν κ (absoluteGain c p) hP).2
  obtain ⟨hHFace,hHi⟩ := face_map D (D.fullLaw E v) ν κ (absoluteGain c v) hV
  have hHiMap : (originalHigh D rv).map (facePerm D)=τ ⊗ₘ hi := by
    rw [←hPV]
    exact hHi.map_eq
  have hPres : MeasurePreserving (noisePerm D) ((originalHigh D rv).prod γ) μ :=
    noise_map D (originalHigh D rv) ν κ (absoluteGain c v) hHiMap
  have hU : Integrable (D.highFaceMark t rv.fullDensity) ((originalHigh D rv).map (facePerm D)) := by
    rw [hHiMap,←hHFace]
    exact face_integrable D hξ hpaths ht (hp.trans hpv.le) E he rv
  obtain ⟨hIF,hRawF⟩ := upper_transport D rv A μ hPres (mark_cont D ht rv) hU hRaw
  obtain ⟨hFib,hPush⟩ := V0808MixedT4FixedNativeFibres.actual D hξ hpaths ht hp hpv E he rp rv
  have hPush' : ∀ᵐ a ∂τ,(J a).map r=lo a := hPush
  have hMap : μ.map H=lv := map_read τ J lo r (lowRead_measurable _) hPush'
  obtain ⟨hL,hPay⟩ := V0808MixedT4FixedCEGlue.payoff τ J r (lowRead_measurable _)
    F u (mark_cont D ht rp).stronglyMeasurable B (test_meas D rv p A mA) hIF hFib hRawF
  change Integrable (fun z=>B z (u z)) (μ.map H) at hL
  change (∫ z,B z (u z) ∂μ.map H)=∫ z,B (H z) (F z) ∂μ at hPay
  rw [hMap] at hL hPay
  have hLow := lower_match D ht hp rp rv hf A
  refine ⟨((hLo.integrable_comp_emb (facePerm D).measurableEmbedding).2 hL).congr hLow,?_⟩
  calc
    _ = ∫ z,B (facePerm D z) (u (facePerm D z)) ∂μp := integral_congr_ae hLow.symm
    _ = ∫ z,B z (u z) ∂lv := hLo.integral_comp' (fun z : Face D=>B z (u z))
    _ = ∫ z,B (H z) (F z) ∂μ := hPay
    _ = ∫ z,B (H (noisePerm D z)) (F (noisePerm D z)) ∂(originalHigh D rv).prod γ :=
      (hPres.integral_comp' (fun z : Noise D=>B (H z) (F z))).symm
    _ = _ := integral_congr_ae (ae_of_all _ (raw_point D (t:=t) (p:=p) rv A))

end
end ColdStartV13.V0808MixedT4FixedNativeCE
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeCE.test_meas
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeCE.mark_cont
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeCE.raw_point
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeCE.upper_transport
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeCE.lower_match
#assert_standard_axioms ColdStartV13.V0808MixedT4FixedNativeCE.fixed
