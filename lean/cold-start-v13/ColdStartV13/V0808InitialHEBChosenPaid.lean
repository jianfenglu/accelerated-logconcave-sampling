import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialSourceScoreMatch

/-! First same-Gamma numerical hEB receiver. The old spatial term is
the selected, positive native likelihood's score on the original padded
tape, with the original predictable Fisher history price. The other
terms are the actual lag and tested weighted mark read supplied by the
physical pole; this lemma does not choose a new chart or likelihood. -/
namespace ColdStartV13.V0808InitialHEBChosenPaid
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas on_chart)
open ColdStartV13.V0808RetainedFisherRealization (mark scheduled)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- On the actual Γ=rawLaw.map E, pay exactly the native old spatial
score of k, the same chart's lag, and its tested weighted upper mark.
The target V is the original entering heat reference (the call uses
radius one); no smooth density or score version is reselected. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀y,0<k y) (V : X→ℝ) {K : NNReal} (hV : LipschitzWith K (gradient V)) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)), Continuous E → Continuous E.symm →
      let Γ := (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let u := score k V ∘ (rawRead b ∘ E.symm)
      let I := ENNReal.ofReal (canonicalFisher F depth ξ V (step+1) (pastLengths (step+1) hist))
      MemLp u 2 Γ ∧
      ∀ (U lag W : State d (n+1)→X) (tested : State d (n+1)→ℝ≥0∞),
        AEMeasurable (fun y=>ENNReal.ofReal (‖lag y‖^2)) Γ →
        (∀ᵐ y ∂Γ,U y=u y+lag y) →
        (∀ᵐ y ∂Γ,ENNReal.ofReal (‖W y‖^2)≤tested y) →
        (∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ)≤
          2*I+(2*(∫⁻y,ENNReal.ofReal (‖lag y‖^2) ∂Γ)+(∫⁻y,tested y ∂Γ)) := by
  intro Λ β ρ n η b hK E hE hInv Γ u I
  let R := rawRead b ∘ E.symm
  let u₀ := score k V
  let u₁ := mark (scheduledPreNoise F depth ξ hist step)
    (length (hist step).1 (hist step).2) ξ p V
  have hMap : MeasurePreserving R Γ ρ :=
    ⟨(rawRead_meas b).comp hInv.measurable,
      on_chart F depth ξ hist step H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk hK E hE hInv⟩
  have hp₀ : 0<p := (by norm_num : (0:ℝ)<10).trans_le hp
  obtain ⟨hOld,hPaid⟩ := scheduled F depth ξ hist step hp₀ V hV
  have hEq : u₀ =ᵐ[ρ] u₁ :=
    V0808InitialSourceScoreMatch.actual F depth ξ hist step hp k hk hkP V hK
  have hOld' : MemLp u₁ 2 ρ := hOld
  have hU₀ : MemLp u₀ 2 ρ := hOld'.ae_eq hEq.symm
  have hu : MemLp u 2 Γ := hU₀.comp_measurePreserving hMap
  have hCost : (∫⁻y,ENNReal.ofReal (‖u y‖^2) ∂Γ)≤I := by
    have hL : Integrable (fun y=>‖u₁ y‖^2) ρ :=
      (memLp_two_iff_integrable_sq_norm hOld'.aestronglyMeasurable).mp hOld'
    have mU : AEMeasurable (fun y=>ENNReal.ofReal (‖u₀ y‖^2)) (Γ.map R) :=
      hMap.map_eq.symm ▸ (hU₀.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
    change (∫⁻y,ENNReal.ofReal (‖u₀ (R y)‖^2) ∂Γ)≤I
    rw [←lintegral_map' mU hMap.measurable.aemeasurable,hMap.map_eq,
      lintegral_congr_ae (hEq.mono (fun y hy=>congrArg (fun v : X=>ENNReal.ofReal (‖v‖^2)) hy)),
      ←ofReal_integral_eq_lintegral_ofReal hL (ae_of_all _ (fun y=>sq_nonneg ‖u₁ y‖))]
    exact ENNReal.ofReal_le_ofReal hPaid
  refine ⟨hu,?_⟩
  intro U lag W tested mLag hU hW
  have mu : AEMeasurable (fun y=>ENNReal.ofReal (‖u y‖^2)) Γ :=
    (hu.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  have triangle (v w : X) : ‖v+w‖^2≤2*(‖v‖^2+‖w‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
      (by nlinarith only [sq_nonneg (‖v‖-‖w‖)])
  calc
    _ ≤ ∫⁻y,2*ENNReal.ofReal (‖u y‖^2)+(2*ENNReal.ofReal (‖lag y‖^2)+tested y) ∂Γ := by
      apply lintegral_mono_ae
      filter_upwards [hU,hW] with y hyU hyW
      have h := ENNReal.ofReal_le_ofReal (triangle (u y) (lag y))
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_ofNat,mul_add] at h
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),hyU,←add_assoc]
      exact add_le_add h hyW
    _ = 2*(∫⁻y,ENNReal.ofReal (‖u y‖^2) ∂Γ)+
        (2*(∫⁻y,ENNReal.ofReal (‖lag y‖^2) ∂Γ)+(∫⁻y,tested y ∂Γ)) := by
      have mU2 : AEMeasurable (fun y => (2 : ℝ≥0∞) * ENNReal.ofReal (‖u y‖^2)) Γ :=
        (aemeasurable_const : AEMeasurable (fun _ => (2 : ℝ≥0∞)) Γ).mul mu
      have mL2 : AEMeasurable (fun y => (2 : ℝ≥0∞) * ENNReal.ofReal (‖lag y‖^2)) Γ :=
        (aemeasurable_const : AEMeasurable (fun _ => (2 : ℝ≥0∞)) Γ).mul mLag
      rw [lintegral_add_left' mU2, lintegral_add_left' mL2,
        lintegral_const_mul'' 2 mu, lintegral_const_mul'' 2 mLag]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl hCost) le_rfl

end
end ColdStartV13.V0808InitialHEBChosenPaid

#assert_standard_axioms ColdStartV13.V0808InitialHEBChosenPaid.actual
#print axioms ColdStartV13.V0808InitialHEBChosenPaid.actual
