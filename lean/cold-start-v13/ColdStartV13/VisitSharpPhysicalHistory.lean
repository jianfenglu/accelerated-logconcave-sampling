import ColdStartV13.VisitSharpHistory
import ColdStartV13.VisitSharpSeed
import ColdStartV13.V0808SharpPositionSuccessor
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.VisitTerminalScheduledSourceEntropy

/-! Both canonical Borel score fields now enter the exact sharp source
functional. This file addresses measurability and the entropy sandwich.
The one-step signed drop is a separate statement. -/
namespace ColdStartV13.VisitSharpPhysicalHistory
open MeasureTheory ProbabilityTheory InformationTheory Set Filter InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitOuterArithmetic ColdStartV13.KineticSourceClockSelector
open ColdStartV13.RandomLengthDisintegration ColdStartV13.PhysicalLengthReplay
open ColdStartV13.VisitSharpObservationKernel ColdStartV13.OuterTableColumns
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitSparePhysical
open ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal
noncomputable section

variable {d p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => (X × X)

private theorem realizePast {j : ℕ} (h : Fin j → ℝ)
    (hs : ∀ i, h i ∈ Ico (1/32:ℝ) (1/16)) :
    ∃ t : ℕ → ℝ×ℝ, pastLengths j t = h := by
  classical
  choose g hg using fun i => exists_sampleLength_eq (hs i)
  let t : ℕ → ℝ×ℝ := fun k => if hk : k<j then g ⟨k,hk⟩ else (0,0)
  refine ⟨t,?_⟩
  funext i
  change sampleLength (1/16) (t i.val).1 (t i.val).2 = h i
  simpa only [t, dite_eq_left i.isLt] using hg i

theorem position_energy (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (hL : 1 ≤ L₀)
    {V : X → ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal} (hLip : LipschitzWith C (gradient V))
    (j : ℕ) (h : Fin j → ℝ) (hs : ∀ i, h i ∈ Ico (1/32:ℝ) (1/16)) :
    let U := fun w : ℝ×S => VisitSharpPosition.mark F n ξ V j (h,w)
    let M := bracketLaw F n ξ L₀ j h
    MemLp U 2 M ∧ (∫ w, ‖U w‖^2 ∂M) ≤ canonicalFisher F n ξ V j h := by
  cases j with
  | zero =>
    obtain ⟨hu,he⟩ := VisitSharpSeed.energy F n ξ L₀ hL hV hLip h
    exact ⟨hu,he.le⟩
  | succ j =>
    intro U M
    obtain ⟨hist,ht⟩ := realizePast h hs
    let κ : Kernel ℝ S := (observe F n ξ (j+1)).comap (fun r => (h,r)) (measurable_const.prodMk measurable_id)
    have hM : M = bracketMeasure L₀ ⊗ₘ κ := bracketLaw_apply F n ξ L₀ (j+1) h
    let : IsProbabilityMeasure (bracketMeasure L₀) := VisitBracketProbability.bracket_probability hL
    have hm : Measurable U :=
      (VisitSharpPosition.mark_measurable F n ξ hV (j+1)).comp (measurable_const.prodMk measurable_id)
    have hSq : Measurable (fun w => ‖U w‖^2) := hm.norm.pow_const 2
    have hsupp : ∀ᵐ r ∂bracketMeasure L₀, r ∈ Ioc (10:ℝ) (VisitPrecisionAverage.endPoint L₀) := by
      unfold bracketMeasure
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    let I := canonicalFisher F n ξ V (j+1) h
    have hI₀ : 0 ≤ I := canonicalFisher_nonneg F n ξ V (j+1) h
    have hpoint : ∀ᵐ r ∂bracketMeasure L₀,
        (∫⁻ z, ENNReal.ofReal (‖U (r,z)‖^2) ∂κ r) ≤ ENNReal.ofReal I := by
      filter_upwards [hsupp] with r hr
      have h1 := V0808SharpPositionSuccessor.actual F n ξ hist j hr.1.le V hLip
      simp only [ht] at h1
      rw [show κ r = observe F n ξ (j+1) (h,r) from rfl, observe_apply]
      have hi := (memLp_two_iff_integrable_sq_norm h1.1.aestronglyMeasurable).1 h1.1
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1.2
    have hbudget : (∫⁻ w, ENNReal.ofReal (‖U w‖^2) ∂M) ≤ ENNReal.ofReal I := by
      rw [hM,Measure.lintegral_compProd hSq.ennreal_ofReal]
      exact (lintegral_mono_ae hpoint).trans_eq (by simp)
    have hi := (lintegral_ofReal_ne_top_iff_integrable hSq.aestronglyMeasurable
      (ae_of_all _ fun w => sq_nonneg ‖U w‖)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
    refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi,?_⟩
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg ‖U w‖)
      hSq.aestronglyMeasurable, ENNReal.toReal_ofReal hI₀] at hh
    exact hh

def sharp (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (V : X → ℝ) (α : ℝ) :
    ∀ j : ℕ, (Fin j → ℝ) → ℝ :=
  VisitCanonicalSharpPair.sharp F n ξ V α (bracketLaw F n ξ L₀)
    (VisitSharpPosition.mark F n ξ V) (VisitSharpMomentum.mark F n ξ)

theorem comparisons (F : Frame p q L X) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {V : X → ℝ} (hV : ContDiff ℝ 1 V) [IsProbabilityMeasure (gibbs V)]
    {C : NNReal} (hLip : LipschitzWith C (gradient V))
    {L₀ : ℝ} (hL : 1 ≤ L₀) {α : ℝ} (hα : α^2*(33:ℝ) ≤ 1/262144)
    (hFin : ∀ j h, (∀ i : Fin j, h i ∈ Ico (1/32:ℝ) (1/16)) →
      sourcePhaseEntropy F n ξ j (gibbs V) h ≠ ⊤) :
    (∀ j, Measurable (sharp F n ξ L₀ V α j)) ∧
    ∀ j h, (∀ i : Fin j, h i ∈ Ico (1/32:ℝ) (1/16)) →
      let Hx := sourcePositionEntropy F n ξ j (gibbs V) h
      let K := sourceMomentumEntropy F n ξ j (gibbs V) h
      let R := sourceRegularizer F n ξ V (1/32) j h
      (K+R)/4 ≤ sharp F n ξ L₀ V α j h-Hx ∧
       sharp F n ξ L₀ V α j h-Hx ≤ 2*(K+R) := by
  exact VisitSharpHistory.comparisons F n hξ hV hL hα
    (VisitSharpPosition.mark F n ξ V) (VisitSharpPosition.mark_measurable F n ξ hV) hFin
    (position_energy F n ξ L₀ hL hV hLip)


/-- Finiteness for a positive history follows from the checked two-sided
Gaussian density estimate on its actual realization. -/
theorem positive_history_finite (F : Frame p q L X) (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (μ : Measure X) [IsProbabilityMeasure μ] {V : X → ℝ}
    (hTarget : HeatTail.heatLaw μ 1 = gibbs V)
    (j : ℕ) (h : Fin (j+1) → ℝ)
    (hs : ∀ i, h i ∈ Ico (1/32:ℝ) (1/16)) :
    sourcePhaseEntropy F n ξ (j+1) (gibbs V) h ≠ ⊤ := by
  obtain ⟨hist,rfl⟩ := realizePast h hs
  unfold sourcePhaseEntropy
  rw [pastKernel_eq_frozenPhase,← hTarget]
  exact (VisitTerminalScheduledSourceEntropy.actual F n hξ hist j μ).1

/-- At the original target, the only separate finiteness check is the
actual Gaussian seed. This seed is independent from the later chart. -/
theorem comparisons_of_seed (F : Frame p q L X) (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (μ : Measure X) [IsProbabilityMeasure μ] {V : X → ℝ} (hV : ContDiff ℝ 1 V)
    [IsProbabilityMeasure (gibbs V)] (hTarget : HeatTail.heatLaw μ 1 = gibbs V)
    {C : NNReal} (hLip : LipschitzWith C (gradient V))
    {L₀ : ℝ} (hL : 1 ≤ L₀) {α : ℝ} (hα : α^2*(33:ℝ) ≤ 1/262144)
    (hSeed : ∀ h, sourcePhaseEntropy F n ξ 0 (gibbs V) h ≠ ⊤) :
    (∀ j, Measurable (sharp F n ξ L₀ V α j)) ∧
    ∀ j h, (∀ i : Fin j, h i ∈ Ico (1/32:ℝ) (1/16)) →
      let Hx := sourcePositionEntropy F n ξ j (gibbs V) h
      let K := sourceMomentumEntropy F n ξ j (gibbs V) h
      let R := sourceRegularizer F n ξ V (1/32) j h
      (K+R)/4 ≤ sharp F n ξ L₀ V α j h-Hx ∧
       sharp F n ξ L₀ V α j h-Hx ≤ 2*(K+R) := by
  apply comparisons F n hξ.le hV hLip hL hα
  intro j h hs
  cases j with
  | zero => exact hSeed h
  | succ j => exact positive_history_finite F n hξ μ hTarget j h hs

end
end ColdStartV13.VisitSharpPhysicalHistory

#assert_standard_axioms ColdStartV13.VisitSharpPhysicalHistory.comparisons

#assert_standard_axioms ColdStartV13.VisitSharpPhysicalHistory.comparisons_of_seed
