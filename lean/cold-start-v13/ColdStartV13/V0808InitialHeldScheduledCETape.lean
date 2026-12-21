import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldScheduledCE

/-! The positive-clock CE receiver on its original normalized high/low
factors. The literal lower read has the actual low marginal, not a chosen
replacement. We expose integrability, Borel marks and the vector tested
identity on lower events. No mixed multiplier or price is used here. -/
namespace ColdStartV13.V0808InitialHeldScheduledCETape
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock clock_image_positive)
open ColdStartV13.VisitReducedInitialRow (paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced_mass)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs face_integrable)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808MixedHeldNativeOUTriple (triple_measurable dropHigh dropHigh_measurable)
open ColdStartV13.V0808MixedHeldOriginalCondExp (lowRead lowRead_measurable anchored_integrable)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×X

def mark (D : Inputs d) (t : ℝ) (f : D.Ambient→ℝ) (a : D.Erased) (q : Q) : X :=
  U (normalized D.spare f a) (D.heatField t a) q.1 q.2

/-- The same native factors supply both densities; `k` is the positive OU
precision-clock separation on the original independent one-Gaussian tape. -/
def OnOriginalTape (D : Inputs d) (E : D.Ambient≃D.Ambient)
    (t p v : ℝ) (rp : D.Factor E p) (rv : D.Factor E v) : Prop :=
  let k := ouPrecisionClock D.retainedMass v p
  0<k ∧ ∀ᵐ a ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
    let hi := sideLaw D.spare rv.fullDensity a
    let lo := sideLaw D.spare rp.fullDensity a
    let μ := hi.prod (stdGaussian X)
    let up := mark D t rv.fullDensity a
    let down := mark D t rp.fullDensity a
    let read := lowRead k
    IsProbabilityMeasure hi ∧ IsProbabilityMeasure lo ∧
    MeasurePreserving read μ lo ∧
    StronglyMeasurable up ∧ StronglyMeasurable down ∧
    Integrable up hi ∧ Integrable down lo ∧
    μ[fun z : Q×X=>up z.1 | (inferInstance : MeasurableSpace Q).comap read] =ᵐ[μ] down ∘ read ∧
    ∀ B : Set Q, MeasurableSet B →
      (∫ q in B,down q ∂lo)=(∫ z in read ⁻¹' B,up z.1 ∂μ)

/-- Turn the established original-factor CE into the exact lower-law
event-tested statement, for the caller's *same* factor witnesses. -/
theorem with_factors (D : Inputs d) (hξ : 0<D.ξ)
    (hpaths : Function.Injective D.paths) {t p v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (rp : D.Factor E p) (rv : D.Factor E v) : OnOriginalTape D E t p v rp rv := by
  unfold OnOriginalTape
  let k := ouPrecisionClock D.retainedMass v p
  let c := D.retainedMass
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc₁ : c≤1/128 :=
    (reduced_mass _ D.reduction (fun i=>(D.reduction_bounds i).1)
      (fun i=>(D.reduction_bounds i).2)).trans
      (paddedCoeff_mass D.C.p D.H D.nw D.C.p1 D.g₁ D.g₂)
  have hk : 0<k := clock_image_positive hc₀ hc₁ hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hCE := V0808InitialHeldScheduledCE.with_factors D hξ hpaths ht hp hpv E he rp rv
  unfold V0808InitialHeldScheduledCE.Conclusion at hCE
  have hByLaw := V0808MixedHeldNormalizedSideLaw.actual D.spare (D.unitLaw E)
    (D.fullLaw E p) (D.fullLaw E v) hc₀ hc₁ hp hpv.le hk rp rv
  have hFace := face_integrable D hξ hpaths ht (hp.trans hpv.le) E he rv
  have hFaces := anchored_integrable D.spare (D.unitLaw E) (D.fullLaw E v) rv (D.heatField t) hFace
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hUp := V0808MixedHeldCanonicalToFace.face_mark_continuous D.spare rv.fullDensity
    (rv.fullSmooth.of_le (by norm_num)) rv.fullPos rv.sideMassPos D.reference hr t D.rootMap
  have hDown := V0808MixedHeldCanonicalToFace.face_mark_continuous D.spare rp.fullDensity
    (rp.fullSmooth.of_le (by norm_num)) rp.fullPos rp.sideMassPos D.reference hr t D.rootMap
  refine ⟨hk,?_⟩
  filter_upwards [hCE,hByLaw,hFaces] with a hC hL hI
  let hi := sideLaw D.spare rv.fullDensity a
  let lo := sideLaw D.spare rp.fullDensity a
  let μ := hi.prod (stdGaussian X)
  let up : Q→X := mark D t rv.fullDensity a
  let down : Q→X := mark D t rp.fullDensity a
  let read : Q×X→Q := lowRead k
  let : IsProbabilityMeasure hi := hL.1
  let : IsProbabilityMeasure lo := hL.2.1
  have hmRead : Measurable read := lowRead_measurable k
  have hMap : μ.map read=lo := by
    change μ.map (lowRead k)=lo
    calc
      _ = (μ.map (V0808MixedHeldNativeOUTriple.triple k)).map dropHigh :=
        (Measure.map_map dropHigh_measurable (triple_measurable k)).symm
      _ = _ := hL.2.2
  have hsUp : StronglyMeasurable up :=
    (hUp.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
  have hsDown : StronglyMeasurable down :=
    (hDown.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
  have hITape : Integrable (fun z : Q×X=>up z.1) μ := hI.comp_fst (stdGaussian X)
  let mQ : MeasurableSpace Q := inferInstance
  let mA : MeasurableSpace (Q×X) := inferInstance
  have hPres : @MeasurePreserving (Q×X) Q mA mQ read μ lo := ⟨hmRead,hMap⟩
  let m : MeasurableSpace (Q×X) := mQ.comap read
  have hCond : μ[fun z : Q×X=>up z.1 | m] =ᵐ[μ] down ∘ read := hC
  have hLow : Integrable down lo := by
    rw [←hMap]
    exact (integrable_map_measure hsDown.aestronglyMeasurable hmRead.aemeasurable).2
      (integrable_condExp.congr hCond)
  have hm : m≤mA := hmRead.comap_le
  have hmLocal : @Measurable (Q×X) Q m mQ read := Measurable.of_comap_le le_rfl
  refine ⟨hL.1,hL.2.1,hPres,hsUp,hsDown,hI,hLow,hCond,?_⟩
  intro B hB
  have hBLocal : @MeasurableSet (Q×X) m (read ⁻¹' B) := hmLocal hB
  have hBAmbient : @MeasurableSet (Q×X) mA (read ⁻¹' B) := hmRead hB
  calc
    (∫ q in B,down q ∂lo) = ∫ z in read ⁻¹' B,down (read z) ∂μ := by
      rw [←hMap]
      exact setIntegral_map hB hsDown.aestronglyMeasurable hmRead.aemeasurable
    _ = ∫ z in read ⁻¹' B,(μ[fun w : Q×X=>up w.1 | m]) z ∂μ :=
      setIntegral_congr_ae (μ:=μ) hBAmbient (hCond.symm.mono (fun _ hz _=>hz))
    _ = _ := setIntegral_condExp (m:=m) (m₀:=mA) (μ:=μ) hm hITape hBLocal

/-- Produce both genuine factors before exposing the tape-sized result. -/
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    ∃ (rp : D.Factor E p) (rv : D.Factor E v), OnOriginalTape D E t p v rp rv := by
  obtain ⟨rp,rv,_⟩ := V0808InitialHeldScheduledCE.actual D hξ hpaths ht hp hpv E he
  exact ⟨rp,rv,with_factors D hξ hpaths ht hp hpv E he rp rv⟩

end
end ColdStartV13.V0808InitialHeldScheduledCETape
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledCETape.with_factors
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledCETape.actual
#print axioms ColdStartV13.V0808InitialHeldScheduledCETape.actual
