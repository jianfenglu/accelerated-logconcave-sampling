import ColdStartV13.V0808MixedLowerPhaseOperatorGrowth
import ColdStartV13.V0808MixedLowerNativePhaseWindow
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0808DirectT4ClockPhaseFirst
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.HeatTail (ballMass)
open ColdStartV13.PosteriorMixedJets (dirObservable expect)
open ColdStartV13.V0808MixedLowerPhaseMomentGrowth (expect_growth_uniform score_read)
open ColdStartV13.V0808MixedLowerPhaseSpatialGrowth (L)
open ColdStartV13.V0808MixedLowerPhaseOperatorGrowth (UniformNorm of_basis)
noncomputable section

/-- Uniform first derivative on the same Gaussian mixture family as the higher jets. -/
theorem first {ι I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis I ℝ E) (μ : ι→Measure E)
    (hProb : ∀ i,IsProbabilityMeasure (μ i)) {R m : ℝ}
    (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) :
    UniformNorm (fun i=>fderiv ℝ (L (μ i))) := by
  apply of_basis e
  intro j
  let B := dirObservable (1:ℝ) (e j)
  obtain ⟨C,hC,hC'⟩ := expect_growth_uniform μ hProb B hR hm hBall
  let n := max B.exponent 1
  refine ⟨C+‖e j‖,add_nonneg hC (norm_nonneg _),n,fun i y=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  have hB₁ : 1≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (1+‖y‖)^B.exponent≤(1+‖y‖)^n :=
    pow_le_pow_right₀ hB₁ (le_max_left _ _)
  have hx : ‖y‖≤(1+‖y‖)^n := (le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hB₁ (le_max_right B.exponent 1))
  change |(fderiv ℝ (L (μ i)) y) (e j)| ≤ (C + ‖e j‖) * (1 + ‖y‖) ^ n
  rw [show fderiv ℝ (L (μ i)) y (e j) =
      expect (μ i) 1 y B-inner ℝ y (e j) from score_read (μ i) (e j) y]
  calc
    _≤|expect (μ i) 1 y B|+|inner ℝ y (e j)| := abs_sub _ _
    _≤C*(1+‖y‖)^n+‖e j‖*(1+‖y‖)^n := add_le_add
      ((hC' i y).trans (mul_le_mul_of_nonneg_left hp hC))
      ((abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm ‖y‖]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    _=_ := by ring

theorem actual {d : ℕ}
    (μ : Measure (ColdStartV13.VisitArrayConditioning.Space d × ColdStartV13.VisitArrayConditioning.Space d))
    [IsProbabilityMeasure μ] (b : ℝ) {ξ : ℝ} (hξ : 0<ξ) :
    let ν := fun p : {p : ℝ // 10≤p}=>V0808MixedLowerNativePhaseWindow.latentPrior μ b ξ p.1
    UniformNorm (fun p=>fderiv ℝ (L (ν p))) := by
  intro ν
  obtain ⟨R,m,hR,hm,hBall⟩ := V0808MixedLowerNativePhaseWindow.shared_ball μ b hξ
  exact first (stdOrthonormalBasis ℝ _) ν
    (fun p=>V0808MixedLowerNativePhaseWindow.latent_prob μ b ξ p.1)
    hR hm (fun p=>hBall p.1 p.2)

end
end ColdStartV13.V0808DirectT4ClockPhaseFirst
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPhaseFirst.first
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPhaseFirst.actual
