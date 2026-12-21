import ColdStartV13.V0808GainAllPathReceiver
import ColdStartV13.V0808GainStarHfull
import ColdStartV13.V0808OriginalGainTimeNative
import ColdStartV13.StandardAxiomAudit

/-! Final exact original gain-time handoff. Both estimates use the same
canonical sampled and old laws. Before absorption normalize one
common coefficient; the strictly local analytic provider supplies
only the signed native primitives, not the final hGain bound. -/
namespace ColdStartV13.V0808GainAllPathNative
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainAllPathReceiver (NativePrimitives gainAll)
open V0808GainStarNormalPoly (coefficient)
open V0808GainTimeSharedCoefficient (QEnvelope shared gain_le time_le)
open V0106EndToEndReceiver (admissible)
open V0106PrefixReceiver (Hist n theta M T)
open V0808MixedT4WeightedQ (canonical)
open V0808TimeOriginalPrefix (F C₀)
open V0106SharedMeasuredEndpoint (delta)
open VisitLengthDensity (law)
open VisitLengthOmega (omega)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open Precision (steps)
open private common_budget from ColdStartV13.V0808GainAllPathReceiver
noncomputable section

/-- Closure of the exact q-polynomial envelope under the same coefficient
maximum used by the native absorption. -/
private theorem envelope_max (g t : ∀ {d : ℕ}, Data d→ℝ)
    (hg : QEnvelope g admissible) (ht : QEnvelope t admissible) :
    QEnvelope (fun C=>shared (g C) (t C)) admissible := by
  obtain ⟨N₁,m₁,D₁,hD₁,H₁⟩ := hg
  obtain ⟨N₂,m₂,D₂,hD₂,H₂⟩ := ht
  refine ⟨max N₁ N₂,max m₁ m₂,D₁+D₂,add_nonneg hD₁ hD₂,?_⟩
  intro d C hA hC
  have hQ' : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
  have hp₁ : C.q⁻¹^m₁≤C.q⁻¹^(max m₁ m₂) := pow_le_pow_right₀ hQ' (le_max_left _ _)
  have hp₂ : C.q⁻¹^m₂≤C.q⁻¹^(max m₁ m₂) := pow_le_pow_right₀ hQ' (le_max_right _ _)
  have hBound {D : ℝ} {m : ℕ} (hSD : D≤D₁+D₂)
      (hp : C.q⁻¹^m≤C.q⁻¹^(max m₁ m₂)) :
      D*C.q⁻¹^m*Real.sqrt C.a≤(D₁+D₂)*C.q⁻¹^(max m₁ m₂)*Real.sqrt C.a :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hSD hp (pow_nonneg (zero_le_one.trans hQ') _) (add_nonneg hD₁ hD₂))
      (Real.sqrt_nonneg _)
  unfold shared
  apply max_le
  · exact mul_nonneg (mul_nonneg (add_nonneg hD₁ hD₂) (pow_nonneg (zero_le_one.trans hQ') _))
      (Real.sqrt_nonneg _)
  · exact max_le ((H₁ C ((le_max_left _ _).trans hA) hC).trans
      (hBound (le_add_of_nonneg_right hD₂) hp₁))
      ((H₂ C ((le_max_right _ _).trans hA) hC).trans
        (hBound (le_add_of_nonneg_left hD₁) hp₂))

theorem actual (η : ∀ {d : ℕ},Data d→ℝ) (hη : QEnvelope η admissible)
    (hPaid : ∃ N : ℕ,∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d),N≤C.A→
      admissible C→∀ (hist : Hist) (step : ℕ),step+1<steps C.A C.k C.s C.κ→
        0≤η C ∧ ∀r : Path C,r.row≠some none→t₀ C r≠0→NativePrimitives C hist step r (η C)) :
    ∃ A : ℕ,0<ConditionDispatch.finalConstant A ∧ ∀ d : ℕ,V0107Main.NativeMain A d := by
  obtain ⟨K,A,hFull⟩ := V0808GainStarHfull.actual
  obtain ⟨N,hPaid⟩ := hPaid
  let g : ∀ {d : ℕ},Data d→ℝ := fun C=>shared (gainAll η C) (coefficient K C)
  have hg : QEnvelope g admissible :=
    envelope_max (fun C=>gainAll η C) (fun C=>coefficient K C)
      (V0808GainAllPathReceiver.envelope η hη) (V0808GainStarNormalPoly.envelope K admissible)
  refine V0808OriginalGainTimeNative.native g hg ⟨max N A,?_⟩
  intro d _ C hA hAdm hist step hj D Λ μ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  obtain ⟨hη₀,hP⟩ := hPaid C ((le_max_left _ _).trans hA) hAdm hist step hj
  have hR := V0808GainAllPathReceiver.actual C hist step hη₀ hP
  have hL := hFull C ((le_max_right _ _).trans hA) hAdm hist step
  have hT : 0≤T C hist (step+1) := (common_budget C hist step).2.2.2.2
  refine ⟨fun r=>(hR r).trans ?_,hL.trans ?_⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (gain_le _ _) hT)
  · exact mul_le_mul_of_nonneg_right (time_le _ _) hT

end
end ColdStartV13.V0808GainAllPathNative
#assert_standard_axioms ColdStartV13.V0808GainAllPathNative.actual
#print axioms ColdStartV13.V0808GainAllPathNative.actual
