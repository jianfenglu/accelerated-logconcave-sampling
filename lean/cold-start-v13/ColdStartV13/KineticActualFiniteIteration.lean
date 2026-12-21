import ColdStartV13.KineticActualIterationCore
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.Lyapunov

/-! Integrate the actual conditional KL over its retained scalar history
after applying the finite kinetic recurrence. -/
namespace ColdStartV13.KineticActualFiniteIteration
open Filter MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticActualIteration
open ColdStartV13.GibbsCurvature ColdStartV13.Lyapunov
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem kinetic_finite_average_kl
    (F : Frame p q L (Space d)) (n N : ℕ) {ξ eps : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) {V : Space d→ℝ}
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (e : ∀ j : ℕ, (Fin j→ℝ)→ℝ)
    (hM : ∀ j, Measurable (e j)) (hI : ∀ j ≤ N, Integrable (e j) (pastLaw j))
    (hE : ∀ j ≤ N, ∀ᵐ k ∂pastLaw j, (sourcePhaseEntropy F n ξ j (gibbs V) k ≠ ⊤) ∧
      0 ≤ e j k ∧ (sourcePhaseEntropy F n ξ j (gibbs V) k).toReal ≤ 8*e j k)
    (hC : ∀ j < N,
        lengthPairTape[fun z => e (j+1) (pastLengths (j+1) z) |
          (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
          fun z => (1-ξ/131072)*e j (pastLengths j z)+2*eps^2) :
    (∫⁻ k, sourcePhaseEntropy F n ξ N (gibbs V) k ∂(pastLaw N)) ≤
      ENNReal.ofReal (8*(Real.exp (-(N:ℝ)*(ξ/131072))*
        (∫ k, e 0 k ∂(pastLaw 0))+262144*eps^2/ξ)) := by
  let ρ := gibbs V
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  let Q := fun j : ℕ => if j≤N then (∫ k, e j k ∂(pastLaw j)) else 0
  have hQ (j : ℕ) : 0 ≤ Q j := by
    by_cases hj : j≤N
    · simpa [Q,hj] using integral_nonneg_of_ae ((hE j hj).mono fun _ h => h.2.1)
    · simp [Q,hj]
  let e' : ∀ j : ℕ, (Fin j→ℝ)→ℝ := fun j k => if j≤N then e j k else 0
  have hM' (j : ℕ) : Measurable (e' j) := by
    by_cases hj : j≤N
    · simpa [e',hj] using hM j
    · simp [e',hj]
  have hI' (j : ℕ) : Integrable (e' j) (pastLaw j) := by
    by_cases hj : j≤N
    · simpa [e',hj] using hI j hj
    · rw [show e' j = fun _ => (0:ℝ) by simp [e',hj]]
      exact integrable_const _
  have hQij (j : ℕ) : Q (j+1) ≤ (1-ξ/131072)*Q j+2*eps^2 := by
    by_cases hj : j<N
    · have hstep : lengthPairTape[fun z => e' (j+1) (pastLengths (j+1) z) |
        (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
          fun z => (1-ξ/131072)*e' j (pastLengths j z)+2*eps^2 := by
        simpa [e',hj.le,Nat.succ_le_of_lt hj] using hC j hj
      simpa [Q,e',hj.le,Nat.succ_le_of_lt hj] using
        integrate_source_conditional_step j hM' hI' hstep
    · have hf : ¬ j+1≤N := by omega
      rw [show Q (j+1) = 0 by simp [Q,hf]]
      exact add_nonneg (mul_nonneg (by linarith) (hQ j)) (by positivity)
  have hIter := iterate (V:=Q) (rate:=ξ/131072) (noise:=2*eps^2) (by positivity)
    (by linarith) (by positivity) (hQ 0) hQij N
  have hConst : 2*eps^2/(ξ/131072) = 262144*eps^2/ξ := by field_simp [hξ.ne']; ring
  rw [hConst,show Q 0 = (∫ k, e 0 k ∂(pastLaw 0)) by simp [Q]] at hIter
  rw [show Q N = (∫ k, e N k ∂pastLaw N) by simp [Q]] at hIter
  let H := sourcePhaseEntropy F n ξ N ρ
  have hHM := sourcePhaseEntropy_measurable F n ξ N ρ
  have hf : Integrable (fun k => (H k).toReal) (pastLaw N) := by
    refine ((hI N le_rfl).const_mul 8).mono' hHM.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hE N le_rfl] with k hk
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hk.2.2
  have hF : ENNReal.ofReal (∫ k, (H k).toReal ∂(pastLaw N)) = ∫⁻ k, H k ∂(pastLaw N) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (by filter_upwards with k; exact ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hE N le_rfl] with k hk
    exact ENNReal.ofReal_toReal hk.1
  change (∫⁻ k, H k ∂pastLaw N) ≤ _
  rw [← hF]
  apply ENNReal.ofReal_le_ofReal
  have hMean := integral_mono_ae hf ((hI N le_rfl).const_mul 8) ((hE N le_rfl).mono fun _ h => h.2.2)
  rw [integral_const_mul] at hMean
  linarith only [hMean,hIter]

end
end ColdStartV13.KineticActualFiniteIteration

#print axioms ColdStartV13.KineticActualFiniteIteration.kinetic_finite_average_kl

#assert_standard_axioms ColdStartV13.KineticActualFiniteIteration.kinetic_finite_average_kl
