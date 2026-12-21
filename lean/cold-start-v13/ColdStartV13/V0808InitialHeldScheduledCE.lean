import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldScheduledCEFace

/-! Unconditional scheduled conditional expectation on the exact same
observed old position and erased array with one fresh OU Gaussian.
All typed factor witnesses are on the original unit/high/low laws. -/
namespace ColdStartV13.V0808InitialHeldScheduledCE
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs face_integrable)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808MixedHeldOriginalCondExp (lowRead)
noncomputable section

/-- Literal conditional expectation at a.e. erased array of the original
high law. Both marks use the same Gibbs heat-reference field. -/
def Conclusion {d : ℕ} (D : Inputs d) (E : D.Ambient≃D.Ambient)
    (t p v : ℝ) (rp : D.Factor E p) (rv : D.Factor E v) : Prop :=
  ∀ᵐ a ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
    let F := normalized D.spare rv.fullDensity a
    let G := normalized D.spare rp.fullDensity a
    let μ := (sideLaw D.spare rv.fullDensity a).prod (stdGaussian (Space d))
    let s := ouPrecisionClock D.retainedMass v p
    let J := D.heatField t a
    μ[fun z : (Space d×Space d)×Space d=>U F J z.1.1 z.1.2 |
      (inferInstance : MeasurableSpace (Space d×Space d)).comap (lowRead s)]
      =ᵐ[μ] fun z=>U G J (lowRead s z).1 (lowRead s z).2

theorem with_factors {d : ℕ} (D : Inputs d) (hξ : 0<D.ξ)
    (hpaths : Function.Injective D.paths) {t p v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (rp : D.Factor E p) (rv : D.Factor E v) : Conclusion D E t p v rp rv := by
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hFace := face_integrable D hξ hpaths ht (hp.trans hpv.le) E he rv
  exact V0808MixedHeldOriginalCondExp.scheduled_receiver D.C D.depth hξ D.hist D.step D.H D.nw D.time
    D.g₁ D.g₂ D.paths hpaths D.reference ht hp hpv D.reduction
    (fun a=>(D.reduction_bounds a).1) (fun a=>(D.reduction_bounds a).2) E he rp rv hFace

/-- Both native factors are constructed from the original schedule. No
integrability, positivity, or factor existence is assumed as an extra input. -/
theorem actual {d : ℕ} (D : Inputs d) (hξ : 0<D.ξ)
    (hpaths : Function.Injective D.paths) {t p v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    ∃ (rp : D.Factor E p) (rv : D.Factor E v),Conclusion D E t p v rp rv := by
  have hFactor (q : ℝ) (hq : 10≤q) : Nonempty (D.Factor E q) :=
    V0808InitialHeldScheduledUpper.native_factor D.C D.depth hξ D.hist D.step D.H D.nw D.time
      D.g₁ D.g₂ D.paths hpaths ht hq D.reduction
      (fun a=>(D.reduction_bounds a).1) (fun a=>(D.reduction_bounds a).2) E he
  obtain ⟨rp⟩ := hFactor p hp
  obtain ⟨rv⟩ := hFactor v (hp.trans hpv.le)
  exact ⟨rp,rv,with_factors D hξ hpaths ht hp hpv E he rp rv⟩
end
end ColdStartV13.V0808InitialHeldScheduledCE
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledCE.with_factors
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledCE.actual
#print axioms ColdStartV13.V0808InitialHeldScheduledCE.actual
