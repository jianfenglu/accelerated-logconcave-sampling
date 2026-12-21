import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticRandomAveragedClosure

/-! Uniform conditional transport estimates imply the L¹ current
needed for averaging over a fresh source length. -/
namespace ColdStartV13.KineticHistoryCurrentIntegrability
open MeasureTheory Filter
open ColdStartV13.KineticRandomNormalization
open scoped MeasureTheory
noncomputable section

theorem history_current_integrable {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] {hx K Q : S→ℝ} {ξ d : ℝ}
    (hξ : 0 < ξ) (hd : 0 ≤ d) (hM : Measurable Q)
    (hHX : Integrable hx ν) (hK : Integrable K ν)
    (hX₀ : 0 ≤ᵐ[ν] hx) (hK₀ : 0 ≤ᵐ[ν] K)
    (hQ : ∀ᵐ s ∂ν, |ξ*Q s| ≤ 2*Real.sqrt ((hx s+d)*K s)) :
    Integrable Q ν := by
  have hI : Integrable (fun s => ((hx s+d)+K s)/ξ) ν :=
    (((hHX.add (integrable_const d)).add hK).div_const ξ)
  refine hI.mono' hM.aestronglyMeasurable ?_
  filter_upwards [hX₀,hK₀,hQ] with s hxs hks hqs
  rw [abs_mul,abs_of_pos hξ] at hqs
  rw [Real.norm_eq_abs]
  apply (le_div_iff₀ hξ).2
  rw [mul_comm (|Q s|) ξ]
  apply hqs.trans
  have hxsd : 0 ≤ hx s+d := add_nonneg hxs hd
  have hdif := sq_nonneg (hx s+d-K s)
  have hroot := Real.sq_sqrt (mul_nonneg hxsd hks)
  apply (sq_le_sq₀ (by positivity) (add_nonneg hxsd hks)).mp
  nlinarith only [hdif,hroot]

/-- Normalization preserves integrability while removing the near-optimal
slack from the pointwise size bound. -/
theorem normalized_history_current_integrable {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] {hx K Q : S→ℝ} {ξ : ℝ}
    (hξ : 0 < ξ) (hM : Measurable Q) (hXM : Measurable hx) (hKM : Measurable K)
    (hHX : Integrable hx ν) (hK : Integrable K ν)
    (hX₀ : 0 ≤ᵐ[ν] hx) (hK₀ : 0 ≤ᵐ[ν] K) :
    Integrable (fun s => normalizedCurrent ξ (hx s) (K s) (Q s)) ν := by
  have hm : Measurable (fun s => normalizedCurrent ξ (hx s) (K s) (Q s)) := by
    unfold normalizedCurrent unitClip
    fun_prop
  have hI : Integrable (fun s => (hx s+K s)/ξ) ν := (hHX.add hK).div_const ξ
  refine hI.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hX₀,hK₀] with s hxs hks
  have h := normalized_current_bound (q:=Q s) hξ hxs hks
  rw [abs_mul,abs_of_pos hξ] at h
  rw [Real.norm_eq_abs]
  exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using h)

end
end ColdStartV13.KineticHistoryCurrentIntegrability

#print axioms ColdStartV13.KineticHistoryCurrentIntegrability.history_current_integrable
#print axioms ColdStartV13.KineticHistoryCurrentIntegrability.normalized_history_current_integrable

#assert_standard_axioms ColdStartV13.KineticHistoryCurrentIntegrability.history_current_integrable
#assert_standard_axioms ColdStartV13.KineticHistoryCurrentIntegrability.normalized_history_current_integrable
