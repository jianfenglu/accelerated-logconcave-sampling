import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldOldFisherBracket

/-! Specialize the original Gaussian-read Tonelli theorem to the
canonical old likelihood selected by the actual scheduled phase.
The predictable Fisher scalar is proved, not supplied. -/
namespace ColdStartV13.V0808InitialHeldOldFisherCanonical
open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.V0808OldPositionFisher (potential)
open ColdStartV13.V0808OldBracketL1 (likelihood bracket_probability)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808ZeroClockPosition (compact)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0808InitialHeldOldFisherAv (observedFibre score_borel)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => (X×X)

def fisher (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (canonicalFisher C.frame depth ξ (potential C) (step+1)
    (pastLengths (step+1) hist))

def price (C : Data d) (k : ℝ→Joint X→ℝ) (p : ℝ) (a : S) : ℝ≥0∞ :=
  ENNReal.ofReal (‖score (k (max 10 p)) (potential C) a‖^2)

theorem fixed (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let β := precisionGain p
    let ν := momentumObservedLaw Λ β (Real.sqrt (1-β^2))
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
      (∫⁻ a,ENNReal.ofReal (‖score k (potential C) a‖^2) ∂ν)≤fisher C depth ξ hist step := by
  intro Λ β ν hK
  let U := position (compact k) (potential C)
  obtain ⟨hU,hPrice⟩ := V0808OldPositionFisher.actual C depth ξ hist step hp k hk hkP hK
  have hUE (a : S) : U a=score k (potential C) a :=
    V0808InitialSourceScoreMatch.absolute_eq k hk hkP (potential C) a
  have hInt : Integrable (fun a=>‖U a‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  calc
    _ = ∫⁻ a,ENNReal.ofReal (‖U a‖^2) ∂ν :=
      lintegral_congr (fun a=>congrArg (fun w : X=>ENNReal.ofReal (‖w‖^2)) (hUE a).symm)
    _ = ENNReal.ofReal (∫ a,‖U a‖^2 ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun a=>sq_nonneg ‖U a‖))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hPrice

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let k := likelihood C depth ξ hist step
    (∫⁻ x,∫⁻ p,observedFibre Λ (max 10 p) x (price C k p)
      ∂bracketMeasure C.L ∂Λ.fst)≤fisher C depth ξ hist step := by
  intro Λ k
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    bracket_probability (by exact_mod_cast C.pars.2.2)
  have hk : Measurable (Function.uncurry k) ∧ ∀ p≥10,
      ContDiff ℝ 2 (k p) ∧ (∀v,0<k p v) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) :=
    V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step
  have mF : Measurable (Function.uncurry (price C k)) :=
    ((score_borel C k hk.1 (fun p hp=>⟨(hk.2 p hp).1,(hk.2 p hp).2.1⟩)).norm.pow_const 2).ennreal_ofReal
  apply V0808InitialHeldOldFisherBracket.actual Λ (C.L:ℝ) (price C k) mF
  intro p
  let q := max 10 p
  have hp : 10≤q := le_max_left _ _
  obtain ⟨hC,hPos,hK⟩ := hk.2 q hp
  exact fixed C depth ξ hist step hp (k q) hC hPos hK

end
end ColdStartV13.V0808InitialHeldOldFisherCanonical
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherCanonical.fixed
#print axioms ColdStartV13.V0808InitialHeldOldFisherCanonical.fixed
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherCanonical.actual
#print axioms ColdStartV13.V0808InitialHeldOldFisherCanonical.actual
