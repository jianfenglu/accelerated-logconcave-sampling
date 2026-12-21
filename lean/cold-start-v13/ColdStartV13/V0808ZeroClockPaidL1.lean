import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808OldPositionFisher
import ColdStartV13.V0808InitialRawMomentumBudget

/-! Absolute fixed-precision integrability of the original old pairing,
and its exact same-draw transfer to the physical zero clock. -/
namespace ColdStartV13.V0808ZeroClockPaidL1
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace WithLp
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.V0808OldPositionFisher (prior potential)
open ColdStartV13.V0808ZeroClockPosition (compact positionRead)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808ZeroClockProduct (momentum oldProduct)
open ColdStartV13.V0808ClosedNativeProduct (output)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitNativeAncestralDensity (vol)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

def excess (Λ : Measure (X×X)) (P : Measure X) : ℝ :=
  (klDiv Λ (P.prod (stdGaussian X))).toReal-(klDiv Λ.fst P).toReal

theorem actual (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let β := precisionGain p
    let ν := momentumObservedLaw Λ β (√(1-β^2))
    klDiv Λ ((prior C).prod (stdGaussian X))≠⊤ →
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    Integrable (oldProduct (prior C) k β) ν ∧
      (∫ z,‖oldProduct (prior C) k β z‖ ∂ν)≤
        canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist)+
          3*p*max 0 (excess Λ (prior C)) := by
  intro Λ β ν hKL hLaw
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let U := position (compact k) (potential C)
  let Z := momentum k β
  have hU := V0808OldPositionFisher.actual C depth ξ hist step hp k hk hkP hLaw
  have hZ := V0808InitialRawMomentumBudget.actual Λ (prior C) hKL hp k hk hkP hLaw
  have hU₂ : Integrable (fun z=>‖U z‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm hU.1.aestronglyMeasurable).mp hU.1
  have hZ₂ : Integrable (fun z=>‖Z z‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm hZ.1.aestronglyMeasurable).mp hZ.1
  have hP (z : X×X) : ‖oldProduct (prior C) k β z‖≤‖U z‖^2+‖Z z‖^2 := by
    change ‖inner ℝ (U z) (Z z)‖≤_
    have hProd : 0 ≤ ‖U z‖ * ‖Z z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hSq : 0 ≤ (‖U z‖ - ‖Z z‖)^2 := sq_nonneg _
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith only [hProd, hSq]
  have hCap : (∫ z,‖Z z‖^2 ∂ν)≤3*p*max 0 (excess Λ (prior C)) := by
    have h3 : 0≤3*p := by linarith
    have h1 : ENNReal.ofReal (3*p)*ENNReal.ofReal (excess Λ (prior C))≤
        ENNReal.ofReal (3*p*max 0 (excess Λ (prior C))) := by
      rw [ENNReal.ofReal_mul h3]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (ENNReal.ofReal (3*p))
    have h2 : (∫⁻ z,ENNReal.ofReal (‖Z z‖^2) ∂ν)≤_ := hZ.2.trans h1
    rw [←ofReal_integral_eq_lintegral_ofReal hZ₂ (ae_of_all _ (fun _=>sq_nonneg _))] at h2
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (integral_nonneg (fun _=>sq_nonneg _)),
      ENNReal.toReal_ofReal (mul_nonneg h3 (le_max_left _ _))] at hh
  have hI : Integrable (oldProduct (prior C) k β) ν := by
    refine (hU₂.add hZ₂).mono' (V0808ZeroClockMean.oldProduct_continuous
      (prior C) k hk hkP β).aestronglyMeasurable (ae_of_all _ hP)
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ z,(‖U z‖^2+‖Z z‖^2) ∂ν :=
      integral_mono_ae hI.norm (hU₂.add hZ₂) (ae_of_all _ hP)
    _ ≤ _ := by rw [integral_add hU₂ hZ₂]; exact add_le_add hU.2 hCap

theorem on_raw (C : Data d)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (e : S≃S) (he : ∀y,e y=slice C 0 y)
    (μ : Measure S) (ν : Measure (X×X))
    (hν : ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
    (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X →
    μ=densityLaw (vol d (n+1)) (raw k b) →
    Integrable (oldProduct (prior C) k β) ν →
      Integrable (output (prior C) (raw k b) α 0 e) (μ.map (slice C 0)) := by
  intro β b α hQ hμ hOld
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hMap := (V0808ZeroClockLaw.actual b hQ k hk hkP μ hμ ν hν).1
  have h0 : slice (n:=n) C 0=(id:S→S) := funext (V0808ClosedNativeChart.zero C)
  rw [h0,Measure.map_id]
  have hR : Measurable (positionRead (d:=d) b) :=
    measurable_fst.prodMk ((lift (d:=d) b).adjoint.continuous.measurable.comp measurable_snd)
  have hOld' : Integrable (oldProduct (prior C) k β) (μ.map (positionRead b)) := by
    rw [hMap]
    exact hOld
  have hPull := (integrable_map_measure hOld'.aestronglyMeasurable hR.aemeasurable).1 hOld'
  refine hPull.congr (ae_of_all _ (fun y=>?_))
  have h := V0808ZeroClockProduct.actual C (prior C) k hk hkP η hη hp e he y
  rw [V0808ClosedNativeChart.zero C y] at h
  exact h.symm

end
end ColdStartV13.V0808ZeroClockPaidL1

#assert_standard_axioms ColdStartV13.V0808ZeroClockPaidL1.actual
#print axioms ColdStartV13.V0808ZeroClockPaidL1.actual
#assert_standard_axioms ColdStartV13.V0808ZeroClockPaidL1.on_raw
#print axioms ColdStartV13.V0808ZeroClockPaidL1.on_raw
