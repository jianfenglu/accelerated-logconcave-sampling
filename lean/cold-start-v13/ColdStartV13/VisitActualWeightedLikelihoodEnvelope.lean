import ColdStartV13.VisitRetainedPositionScore
import ColdStartV13.SourceGaussianTails

namespace ColdStartV13.VisitActualWeightedLikelihoodEnvelope
open MeasureTheory Filter Set Real
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.SourceGaussianTails (polynomial_absorbed_in_gaussian)
open ColdStartV13.OUIntegratedMark (clock)
open scoped ENNReal Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem actual_weighted_likelihood_envelope
    (m : Measure F) (g : F → ℝ) (hg : Measurable g) (hg₀ : ∀ o, 0 < g o)
    (ℓ : E → F → ℝ) (x : E) (y : F) {t : ℝ} (ht : 0 < t)
    {s : Set E} (hs : s ∈ 𝓝 x) {a C D : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (n : ℕ) (hGauss : Integrable (fun o : F => exp (-(a/2)*‖o‖^2)) m)
    (hLm : ∀ x' ∈ s, Measurable (ℓ x')) 
    (hDm : AEStronglyMeasurable (fun o => fderiv ℝ (fun x' => ℓ x' o) x)
      (m.withDensity (fun o => ENNReal.ofReal (g o))))
    (hL : ∀ x' ∈ s, ∀ o, g o * exp (ℓ x' o) ≤ C*exp (-a*‖o‖^2))
    (hDpoly : ∀ x' ∈ s, ∀ o, ‖fderiv ℝ (fun z => ℓ z o) x'‖ ≤ D*(1+‖o‖)^n) :
    derivativeEnvelope (m.withDensity (fun o => ENNReal.ofReal (g o))) ℓ t y x := by
  let γ := m.withDensity (fun o => ENNReal.ofReal (g o))
  obtain ⟨K,hK,hKbound⟩ := polynomial_absorbed_in_gaussian ha n
  have hTm (x' : E) (hx : x'∈s) : Measurable (weightedLikelihood ℓ t y x') := by
    unfold weightedLikelihood clockLogLikelihood
    exact (hLm x' hx |>.add (by fun_prop)).exp
  have ht₀ : 0 ≤ clock t := by
    unfold clock
    rw [sub_nonneg,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hLe x' o : weightedLikelihood ℓ t y x' o ≤ exp (ℓ x' o) := by
    unfold weightedLikelihood clockLogLikelihood
    exact exp_le_exp.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  let major : F → ℝ := fun o => C*D*K*exp (-(a/2)*‖o‖^2) / g o
  have hmajor (c : ℝ) : Integrable (fun o : F => c*exp (-(a/2)*‖o‖^2)/g o) γ := by
    apply (integrable_withDensity_iff_integrable_smul' (hg.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    refine (hGauss.const_mul c).congr (ae_of_all _ fun o => ?_)
    simp only [ENNReal.toReal_ofReal (hg₀ o).le,smul_eq_mul]
    field_simp [(hg₀ o).ne']
  have hx := mem_of_mem_nhds hs
  refine ⟨s,major,hs,(show ∀ᶠ z in 𝓝 x, z∈s from hs).mono (fun x' hx' => (hTm x' hx').aestronglyMeasurable),?_,
    (hTm x hx).aestronglyMeasurable.smul hDm,hmajor (C*D*K),?_⟩
  · refine (hmajor C).mono' (hTm x hx).aestronglyMeasurable (ae_of_all _ fun o => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ weightedLikelihood ℓ t y _ o from exp_nonneg _), le_div_iff₀ (hg₀ o),mul_comm _ (g o)]
    refine (mul_le_mul_of_nonneg_left (hLe x o) (hg₀ o).le).trans ((hL x hx o).trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg ‖o‖)])) hC
  · exact ae_of_all _ fun o x' hx' => by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ weightedLikelihood ℓ t y _ o from exp_nonneg _)]
      unfold major
      apply (le_div_iff₀ (hg₀ o)).mpr
      have hw := (mul_le_mul_of_nonneg_left (hLe x' o) (hg₀ o).le).trans (hL x' hx' o)
      have h := mul_le_mul hw (hDpoly x' hx' o) (norm_nonneg _) (by positivity)
      calc
        _ ≤ (C*exp (-a*‖o‖^2))*(D*(1+‖o‖)^n) := by
          convert h using 1
          ring
        _ = (C*D)*((1+‖o‖)^n*exp (-a*‖o‖^2)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hKbound ‖o‖ (norm_nonneg _)) (mul_nonneg hC hD)).trans_eq (by ring)

end
end ColdStartV13.VisitActualWeightedLikelihoodEnvelope
