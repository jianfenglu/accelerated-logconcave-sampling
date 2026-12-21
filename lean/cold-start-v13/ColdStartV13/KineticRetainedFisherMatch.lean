import ColdStartV13.KineticSourceHeatScore
import ColdStartV13.KineticReferenceScore
import ColdStartV13.SourceScheduledFisher

/-! Heat and current proofs use exactly the same canonical retained
source position score. -/
namespace ColdStartV13.KineticRetainedFisherMatch
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.KineticSourceHeatScore
open ColdStartV13.KineticAfterFisherPhase ColdStartV13.KineticReferenceScore
open ColdStartV13.SourceScheduledFisher ColdStartV13.SourcePhaseFisher
open ColdStartV13.SourcePhaseRetained ColdStartV13.HeatNoiseScore
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem actualAfterScore_eq_retainedPositionScore
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (p : Measure E) [IsProbabilityMeasure p]
    {b : ℝ} (hb : 0 < b) (ξ : ℝ) {V : E→ℝ} (hV : Continuous V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hEq : heatLaw p (b^2) = gibbs V) (z : E×E) :
    actualAfterScore ρ b ξ p z = retainedPositionScore ρ b ξ V z := by
  change logDensityScore ((retainedPrior ρ ξ).condKernel z.2) (b^2) z.1 -
      logDensityScore p (b^2) z.1 =
    logDensityScore ((retainedPrior ρ ξ).condKernel z.2) (b^2) z.1 + gradient V z.1
  rw [heat_gibbs_reference_score p (sq_pos_of_pos hb) hV hIV hEq,sub_neg_eq_add]

variable {a d : ℕ} {q L : ℝ} [Nontrivial (Space d)]

/-- Source energy drop uses the very same retained-position score as
scheduled_source_positionFisher, including the shared phase law and
all Gaussian scales. -/
theorem source_retained_regularizer_le_gap (F : Frame a q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hist : ℕ→ℝ×ℝ) (j : ℕ) {U V : Space d→ℝ}
    {m ell : ℝ} (hell : 0 ≤ ell) (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hV : Continuous V) (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hm : 0 ≤ m) (hSC : StrongConvexOn Set.univ m U) :
    let Λ := scheduledPreNoise F n ξ hist j
    let Δ := phaseLaw F n ξ hist (j+1)
    let b := length (hist j).1 (hist j).2
    let Q := gibbs U
    let K := (klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal
    let H := klDiv Δ ((gibbs V).prod (stdGaussian (Space d)))
    let A := klDiv Λ (Q.prod (stdGaussian (Space d)))
    let I := ∫ z : Space d×Space d, ‖retainedPositionScore Λ b ξ V z‖^2 ∂Δ
    ell/2 ≤ b → heatLaw Q (b^2) = gibbs V → A ≠ ⊤ →
      ell^2/128*I+ξ*K ≤ A.toReal-H.toReal := by
  intro Λ Δ b Q K H A I hb hEq hA
  let : IsProbabilityMeasure Q := gibbs_probability hIU
  have hs := source_noises_real_regularizer_le_gap F n hξ hist j hell hU hIU hm hSC hb hA
  change ell^2/128*(∫ z : Space d×Space d, ‖actualAfterScore Λ b ξ Q z‖^2 ∂Δ)+ξ*K ≤
    A.toReal-(klDiv Δ ((heatLaw Q (b^2)).prod (stdGaussian (Space d)))).toReal at hs
  have hb' : 0 < b := length_pos _ _
  have hI : (∫ z : Space d×Space d, ‖actualAfterScore Λ b ξ Q z‖^2 ∂Δ) = I := by
    apply integral_congr_ae
    filter_upwards with z
    rw [actualAfterScore_eq_retainedPositionScore Λ Q hb' ξ hV hIV hEq]
  rw [hI,hEq] at hs
  exact hs

end
end ColdStartV13.KineticRetainedFisherMatch

#print axioms ColdStartV13.KineticRetainedFisherMatch.source_retained_regularizer_le_gap
