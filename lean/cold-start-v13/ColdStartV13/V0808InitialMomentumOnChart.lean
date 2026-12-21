import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialRawPhase
import ColdStartV13.V0808InitialRawMomentumBudget

/-! Exact finite-p momentum L² on the original native padded
readout, composed with the same fixed physical chart inverse. -/
namespace ColdStartV13.V0808InitialMomentumOnChart
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas on_chart)
open ColdStartV13.V0808ZeroClockProduct (momentum)
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    (P : Measure X) [IsProbabilityMeasure P]
    (hKL : klDiv (phaseLaw F depth ξ hist (step+1)) (P.prod (stdGaussian X))≠⊤)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)),Continuous E → Continuous E.symm →
      let μ := (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let z := momentum k β ∘ (rawRead b ∘ E.symm)
      MemLp z 2 μ ∧ (∫⁻ y,ENNReal.ofReal (‖z y‖^2) ∂μ)≤
        ENNReal.ofReal (3*p)*ENNReal.ofReal ((klDiv Λ (P.prod (stdGaussian X))).toReal-(klDiv Λ.fst P).toReal) := by
  intro Λ β ρ n η b hK E hE hI μ z
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let T := rawRead b ∘ E.symm
  obtain ⟨hL,hI₂⟩ := V0808InitialRawMomentumBudget.actual Λ P hKL hp k hk hkP hK
  have hT : MeasurePreserving T μ ρ :=
    ⟨(rawRead_meas _).comp hI.measurable,
      on_chart F depth ξ hist step H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk hK E hE hI⟩
  refine ⟨hL.comp_measurePreserving hT,?_⟩
  let G := fun x : X×X=>ENNReal.ofReal (‖momentum k β x‖^2)
  have hG : Measurable G :=
    ((V0808InitialRawMomentumBudget.continuous_momentum k hk hkP β).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ y,G (T y) ∂μ)≤_
  rw [←lintegral_map hG hT.measurable,hT.map_eq]
  exact hI₂

end
end ColdStartV13.V0808InitialMomentumOnChart

#assert_standard_axioms ColdStartV13.V0808InitialMomentumOnChart.actual
#print axioms ColdStartV13.V0808InitialMomentumOnChart.actual
