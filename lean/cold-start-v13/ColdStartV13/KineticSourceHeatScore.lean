import ColdStartV13.KineticSourceHeatRule
import ColdStartV13.KineticAfterFisherPhase

/-! The output regularizer in the source heat rule is the canonical
post-refresh relative position score integrated under the source phase. -/
namespace ColdStartV13.KineticSourceHeatScore
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonMomentStep ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.PhysicalLengthReplay ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.KineticSourceHeatRule ColdStartV13.KineticAfterFisherPhase
open ColdStartV13.V13HeatRule ColdStartV13.V13HeatRuleFiniteMoment
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {p d : ℕ} {q L : ℝ} [Nontrivial (Space d)]

theorem source_noises_real_regularizer_le_gap (F : Frame p q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hist : ℕ→ℝ×ℝ) (j : ℕ) {U : Space d→ℝ} {m ell : ℝ}
    (hell : 0 ≤ ell) (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hm : 0 ≤ m) (hSC : StrongConvexOn Set.univ m U) :
    let Λ := actualShiftedPhase F n ξ hist j
    let Δ := phaseLaw F n ξ hist (j+1)
    let b := length (hist j).1 (hist j).2
    let Q := gibbs U
    let q₀ := heatLaw Q (b^2)
    let K := (klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal
    let H := klDiv Δ (q₀.prod (stdGaussian (Space d)))
    let A := klDiv Λ (Q.prod (stdGaussian (Space d)))
    let I := ∫ z : Space d×Space d, ‖actualAfterScore Λ b ξ Q z‖^2 ∂Δ
    ell/2 ≤ b → A ≠ ⊤ → ell^2/128*I+ξ*K ≤ A.toReal-H.toReal := by
  intro Λ Δ b Q q₀ K H A I hb hA
  let : IsProbabilityMeasure Q := gibbs_probability hIU
  have hb' : 0 < b := length_pos _ _
  obtain ⟨hR,hD⟩ := actual_phase_heat_rule F n hξ hist j hell hU hIU hm hSC hb hA
  have hO : afterPositionEnergy Λ (b^2) ξ Q = I :=
    afterPositionEnergy_eq_physical_score_integral Λ hb' ξ Q
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hf : H ≠ ⊤ := ne_top_of_le_ne_top hA ((le_add_right (le_refl H)).trans hD)
  let : IsProbabilityMeasure Δ := (phaseLaw_hasMoment F n ξ hist (j+1)).1
  let : IsProbabilityMeasure q₀ := isProbabilityMeasure_heatLaw Q (b^2)
  let κ := Δ.condKernel
  have hκ : Δ.fst ⊗ₘ κ = Δ := Δ.disintegrate κ
  have hCh := klDiv_compProd_eq_add Δ.fst q₀ κ
    (Kernel.const (Space d) (stdGaussian (Space d)))
  rw [Measure.compProd_const,Measure.compProd_const,hκ] at hCh
  change klDiv Δ (q₀.prod (stdGaussian (Space d))) ≠ ⊤ at hf
  have hKf : klDiv Δ (Δ.fst.prod (stdGaussian (Space d))) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (hCh ▸ hf)).2
  have h := (finite_entropy_drop_of_extended hA hR hD).1.trans
    (finite_entropy_drop_of_extended hA hR hD).2
  change (ENNReal.ofReal (ell^2/128*afterPositionEnergy Λ (b^2) ξ Q)+
    ENNReal.ofReal ξ*klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal ≤ A.toReal-H.toReal at h
  rw [hO,ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKf),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hξ,ENNReal.toReal_ofReal (by positivity)] at h
  exact h

end
end ColdStartV13.KineticSourceHeatScore

#print axioms ColdStartV13.KineticSourceHeatScore.source_noises_real_regularizer_le_gap
