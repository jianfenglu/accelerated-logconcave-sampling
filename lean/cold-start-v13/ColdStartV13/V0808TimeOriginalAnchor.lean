import ColdStartV13.V0808OldBracketL1
import ColdStartV13.V0808GainOldEntropy

/-! Absolute integrability of the literal old precision pairing. Its
position score still uses the original half-clock heat reference. The
conditional momentum entropy can be bounded against the already
verified heat position reference; neither the phase nor either score
appearing in the old pairing changes. -/
namespace ColdStartV13.V0808TimeOriginalAnchor
open Set Filter MeasureTheory ProbabilityTheory InformationTheory WithLp InnerProductSpace
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808OldPositionFisher (prior potential)
open ColdStartV13.V0808ZeroClockProduct (oldProduct momentum)
open ColdStartV13.V0808ZeroClockPosition (compact)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808ZeroClockPaidL1 (excess)
open ColdStartV13.V0808OldBracketL1 (mean likelihood)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) :
    Integrable (mean C depth ξ hist step) (bracketMeasure C.L) := by
  let P := prior C
  let Λ := phaseLaw C.frame depth ξ hist (step+1)
  let ν := heatLaw P 1
  let k := likelihood C depth ξ hist step
  let L : ℝ := C.L
  let A := canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist)
  let B := max 0 (excess Λ ν)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let : IsProbabilityMeasure P := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw _ _
  have hKL : klDiv Λ (ν.prod γ)≠⊤ := V0808GainOldEntropy.actual C.frame depth hξ hist step P
  have hL : 1≤L := by
    change (1:ℝ)≤(C.L:ℝ)
    exact_mod_cast C.pars.2.2
  have hK := V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step
  have hS : ∀p≥10,ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) :=
    fun p hp=>⟨(hK.2 p hp).1,(hK.2 p hp).2.1⟩
  have hM := V0808OldBracketTransport.measured P Λ k hK.1 hS L
  have hRow (p : ℝ) (hp : 10≤p) :
      (∫ y,‖oldProduct P (k p) (precisionGain p) y‖ ∂V0808OldBracketTransport.read Λ p)≤A+3*p*B := by
    obtain ⟨hkp,hkpP,hLaw⟩ := hK.2 p hp
    let ρ := V0808OldBracketTransport.read Λ p
    let U := position (compact (k p)) (potential C)
    let Z := momentum (k p) (precisionGain p)
    have hU := V0808OldPositionFisher.actual C depth ξ hist step hp (k p) hkp hkpP hLaw
    have hZ := V0808InitialRawMomentumBudget.actual Λ ν hKL hp (k p) hkp hkpP hLaw
    have iU : Integrable (fun y=>‖U y‖^2) ρ :=
      (memLp_two_iff_integrable_sq_norm hU.1.aestronglyMeasurable).1 hU.1
    have iZ : Integrable (fun y=>‖Z y‖^2) ρ :=
      (memLp_two_iff_integrable_sq_norm hZ.1.aestronglyMeasurable).1 hZ.1
    have n3 : 0≤3*p := by linarith
    have hIZ : (∫ y,‖Z y‖^2 ∂ρ)≤3*p*B := by
      have hE : (∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂ρ)≤ENNReal.ofReal (3*p*B) := by
        rw [ENNReal.ofReal_mul n3]
        exact hZ.2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_right 0 (excess Λ ν))) _)
      rw [←ofReal_integral_eq_lintegral_ofReal iZ (ae_of_all _ (fun _=>sq_nonneg _))] at hE
      have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      have nL : 0≤∫ y,‖Z y‖^2 ∂ρ := integral_nonneg (fun _=>sq_nonneg _)
      have nB : 0≤B := le_max_left (0:ℝ) (excess Λ ν)
      have nR : 0≤3*p*B := mul_nonneg n3 nB
      rw [ENNReal.toReal_ofReal nL,ENNReal.toReal_ofReal nR] at hR
      exact hR
    have hDom (y : S) : ‖oldProduct P (k p) (precisionGain p) y‖≤‖U y‖^2+‖Z y‖^2 := by
      change ‖inner ℝ (U y) (Z y)‖≤_
      have hSq := sq_nonneg (‖U y‖-‖Z y‖)
      have hProd := mul_nonneg (norm_nonneg (U y)) (norm_nonneg (Z y))
      have hYoung : ‖U y‖*‖Z y‖≤‖U y‖^2+‖Z y‖^2 := by
        nlinarith only [hSq,hProd]
      exact (norm_inner_le_norm (U y) (Z y)).trans hYoung
    have hi : Integrable (oldProduct P (k p) (precisionGain p)) ρ :=
      (iU.add iZ).mono' (V0808ZeroClockMean.oldProduct_continuous P (k p) hkp hkpP
        (precisionGain p)).aestronglyMeasurable (ae_of_all _ hDom)
    have hMono := integral_mono hi.norm (iU.add iZ) hDom
    refine hMono.trans ?_
    change (∫ y,‖U y‖^2+‖Z y‖^2 ∂ρ)≤A+3*p*B
    rw [integral_add iU iZ]
    exact add_le_add hU.2 hIZ
  change Integrable (V0808OldBracketTransport.mean P Λ k) (bracketMeasure L)
  exact V0808OldBracketTransport.integrable P Λ k hL hM A B (le_max_left _ _) hRow

end
end ColdStartV13.V0808TimeOriginalAnchor
#assert_standard_axioms ColdStartV13.V0808TimeOriginalAnchor.actual
