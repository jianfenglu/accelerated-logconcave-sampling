import ColdStartV13.VisitActualGaussianScoreEnvelope
import ColdStartV13.VisitKernelOUScoreMeasurability
import ColdStartV13.VisitRetainedOUTimeBudget
import ColdStartV13.VisitAdjointDensityMoment
import ColdStartV13.PolynomialMoment
import ColdStartV13.VisitPositionMixedScore

namespace ColdStartV13.VisitActualUpperPositionPriceInputs

open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity stdGaussian_eq_density)
open ColdStartV13.VisitGaussianAbsoluteDensityIntegrable (integrable_gaussian_absolute_density)
open ColdStartV13.SourceGaussianTails (polynomial_absorbed_in_gaussian)
open ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.VisitKernelOUScoreMeasurability
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open scoped ENNReal ContDiff
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

theorem integrable_score_on_gaussian_tilt (U : X → ℝ) (F : X → X)
    (hU : Measurable U) (hF : Measurable F)
    (n : ℕ) {a C D : ℝ} (ha : 0<a) (hC : 0≤C) (hD : 0≤D)
    (hL : ∀ o, stdDensity o * exp (U o) ≤ C*exp (-a*‖o‖^2))
    (hP : ∀ o, ‖F o‖ ≤ D*(1+‖o‖)^n) :
    Integrable F ((stdGaussian X).tilted U) := by
  by_cases hI : Integrable (fun o => exp (U o)) Γ
  · apply (integrable_tilted_iff hI F).2
    rw [stdGaussian_eq_density]
    have hd : Measurable (stdDensity (F:=X)) := by unfold stdDensity; fun_prop
    apply (integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    obtain ⟨B,hB,hBnd⟩ := polynomial_absorbed_in_gaussian ha n
    have hG := (integrable_gaussian_absolute_density (E:=X) ha).const_mul (C*D*B)
    apply hG.mono' ((hd.ennreal_ofReal.ennreal_toReal.smul (hU.exp.smul hF)).aestronglyMeasurable)
    refine ae_of_all _ fun o => ?_
    have hd0 : 0 ≤ stdDensity o := by unfold stdDensity; positivity
    change ‖(ENNReal.ofReal (stdDensity o)).toReal • (exp (U o) • F o)‖ ≤ _
    simp only [ENNReal.toReal_ofReal hd0, norm_smul, Real.norm_of_nonneg hd0,
      Real.norm_of_nonneg (exp_nonneg _)]
    have h := mul_le_mul (hL o) (hP o) (norm_nonneg _) (by positivity)
    calc
      _ ≤ (C*exp (-a*‖o‖^2))*(D*(1+‖o‖)^n) := by simpa only [mul_assoc] using h
      _ = (C*D)*((1+‖o‖)^n*exp (-a*‖o‖^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hBnd ‖o‖ (norm_nonneg _))
        (mul_nonneg hC hD)).trans_eq (by ring)
  · rw [tilted_of_not_integrable hI]
    simp

theorem actual_upper_score_price_inputs (ν : Measure X) [IsProbabilityMeasure ν]
    (κhi : Kernel X X) [IsMarkovKernel κhi] (U : X → X → ℝ)
    (hU : ContDiff ℝ 2 (Function.uncurry U))
    (hκ : ∀ x, κhi x = (stdGaussian X).tilted (U x))
    (M : X → X →L[ℝ] X) (hM : Continuous M)
    (q : S → ℝ≥0∞) (hμ : ν ⊗ₘ κhi = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ y ∂(volume : Measure X).prod volume,
      q y ≤ ENNReal.ofReal (C*exp (-b*‖y‖^2)))
    (hCond : ∀ x, ∃ a>0, ∃ C₀≥0, ∀ o, stdDensity o*exp (U x o) ≤ C₀*exp (-a*‖o‖^2))
    (n m : ℕ) {D K : ℝ} (hD : 0≤D) (hK : 0≤K)
    (hScore : ∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n)
    (hRoot : ∀ x, ‖M x‖ ≤ K*(1+‖x‖)^m) :
    let μ := ν ⊗ₘ κhi
    let F := fun z : S => upperPositionScore U z.1 z.2
    let W := fun z : S => M z.1 (momScore (Function.uncurry U) z)
    StronglyMeasurable W ∧ MemLp W 2 μ ∧ StronglyMeasurable F ∧ MemLp F 2 μ ∧
      Measurable (Function.uncurry (fibreEnergy κhi F)) := by
  intro μ F W
  let L := Function.uncurry U
  let P := siteGradient (VisitRelativeScoreSlots.left (M:=X) (P:=X))
  let O := siteGradient (VisitRelativeScoreSlots.right (M:=X) (P:=X))
  have he (z : S) : F z = posScore L z :=
    (posScore_eq_gradient L z (hU.differentiable (by decide) z)).symm
  have hmF : StronglyMeasurable F := by
    rw [show F = posScore L from funext he]
    exact (posScore_smooth L hU).continuous.stronglyMeasurable
  have hmW : StronglyMeasurable W :=
    ((hM.comp continuous_fst).clm_apply (momScore_smooth L hU).continuous).stronglyMeasurable
  have hMoment : ExponentialSquareMoment.HasMoment μ := by
    dsimp only [μ]
    rw [hμ]
    exact VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hTail
  have hF (z : S) : ‖F z‖ ≤ (‖P‖*D)*(1+‖z‖)^n := by
    rw [he]
    exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hScore z) (norm_nonneg P)).trans_eq (by ring))
  have hW (z : S) : ‖W z‖ ≤ (K*(‖O‖*D))*(1+‖z‖)^(m+n) := by
    have hw : ‖momScore L z‖ ≤ (‖O‖*D)*(1+‖z‖)^n :=
      (O.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hScore z) (norm_nonneg O)).trans_eq (by ring))
    have hR := (hRoot z.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 1+‖z.1‖≤1+‖z‖ by linarith [norm_fst_le z]) m) hK)
    refine ((M z.1).le_opNorm _).trans ((mul_le_mul hR hw (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [pow_add]; ring
  have hfibre (x : X) : Integrable (fun o => F (x,o)) (κhi x) := by
    obtain ⟨a,ha,C₀,hC₀,hL⟩ := hCond x
    rw [hκ x]
    have hu : Measurable (U x) :=
      (hU.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    refine integrable_score_on_gaussian_tilt _ _ hu
      (hmF.measurable.comp measurable_prodMk_left) n ha hC₀
      (D:=(‖P‖*D)*(1+‖x‖)^n) (by positivity) hL ?_
    intro o
    have hmax : 1+‖(x,o)‖ ≤ (1+‖x‖)*(1+‖o‖) := by
      rw [Prod.norm_def]
      rcases le_total ‖x‖ ‖o‖ with h|h
      · rw [max_eq_right h]
        nlinarith [norm_nonneg x,mul_nonneg (norm_nonneg x) (norm_nonneg o)]
      · rw [max_eq_left h]
        nlinarith [norm_nonneg o,mul_nonneg (norm_nonneg x) (norm_nonneg o)]
    exact (hF (x,o)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hmax n) (by positivity : 0≤‖P‖*D)).trans_eq
      (by rw [mul_pow]; ring))
  exact ⟨hmW,PolynomialMoment.memLp_two_of_growth hMoment hmW.aestronglyMeasurable _ (.of_forall hW),
    hmF,PolynomialMoment.memLp_two_of_growth hMoment hmF.aestronglyMeasurable _ (.of_forall hF),
    fibreEnergy_measurable_of_observed κhi F (kernel_ouMark_hs_energy_measurable κhi F hmF hfibre)⟩

end
end ColdStartV13.VisitActualUpperPositionPriceInputs
