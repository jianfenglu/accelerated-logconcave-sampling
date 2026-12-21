import ColdStartV13.KineticActualFinitePhase
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.KineticExtendedBudget
import ColdStartV13.KineticSourceHistoryParam
import ColdStartV13.ComparisonPhaseBounds
import ColdStartV13.KineticPhaseEntropyBudget
import ColdStartV13.StandardAxiomAudit

/-! Exact source drop with its dissipated phase KL kept extended-valued
until finiteness is discharged. -/
namespace ColdStartV13.KineticActualExtendedDrop
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonMixedMoment ColdStartV13.ComparisonEntropySchedule
open ColdStartV13.KineticSourceHistoryParam ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.KineticCanonicalFisherHistory ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.KineticActualFinitePhase ColdStartV13.KineticExtendedBudget
open ColdStartV13.ComparisonPhaseBounds ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem canonicalFisher_integrable_on_history (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {M : NNReal}
    (hVL : LipschitzWith M (fderiv ℝ V)) (j : ℕ) :
    Integrable (canonicalFisher F n ξ V j) (pastLaw j) := by
  cases j with
  | zero =>
    exact integrable_const _
  | succ j =>
    obtain ⟨C,_,hI⟩ := actual_parameterFisher_uniform F n ξ j hV hVL
    rw [lengthParametersLaw_product] at hI
    let f := fun k : Fin (j+1)→ℝ => ((fun i : Fin j => k i.castSucc),k (Fin.last j))
    have hMP : MeasurePreserving f (pastLaw (j+1)) ((pastLaw j).prod lengthScalarLaw) :=
      splitLength_measurePreserving j
    change Integrable (parameterFisher F n ξ j V ∘ f) (pastLaw (j+1))
    apply (integrable_map_measure _
      hMP.measurable.aemeasurable).1
    · rw [hMP.map_eq]; exact hI
    · rw [hMP.map_eq]; exact hI.aestronglyMeasurable

theorem sourceSharp_integrable (F : Frame p q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    {M : NNReal} (hVL : LipschitzWith M (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j))
    (hLo : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k)/4 ≤
        Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k)
    (hHi : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k ≤
        2*(sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k))
    (j : ℕ) (hF : (∫⁻ k, sourcePhaseEntropy F n ξ j (gibbs V) k ∂pastLaw j) ≠ ⊤) :
    Integrable (Hsharp j) (pastLaw j) ∧ 0 ≤ᵐ[pastLaw j] Hsharp j := by
  let ρ := gibbs V
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  let H := fun k => (sourcePhaseEntropy F n ξ j ρ k).toReal
  let I := canonicalFisher F n ξ V j
  have hHM := sourcePhaseEntropy_measurable F n ξ j ρ
  have hH : Integrable H (pastLaw j) :=
    integrable_toReal_of_lintegral_ne_top hHM.aemeasurable hF
  have hS : ∀ᵐ k ∂pastLaw j, 0 ≤ Hsharp j k ∧ Hsharp j k ≤ 4*(H k+I k) := by
    filter_upwards [past_scalar_supported j,ae_lt_top hHM hF] with k hs hf
    let X := sourcePositionEntropy F n ξ j ρ k
    let K := sourceMomentumEntropy F n ξ j ρ k
    let R := sourceRegularizer F n ξ V (1/32) j k
    let P := pastKernel F n ξ j k
    let : IsProbabilityMeasure P := (pastKernel_markov F n ξ j).isProbabilityMeasure k
    have hHeq : H k = X+K := by unfold H X K sourceMomentumEntropy; ring
    have hX : 0 ≤ X := ENNReal.toReal_nonneg
    have hK : 0 ≤ K := by
      have he := (phase_conditional_entropy_eq P ρ (stdGaussian (Space d)) hf.ne).2.2
      change 0 ≤ (klDiv P (ρ.prod (stdGaussian (Space d)))).toReal-(klDiv P.fst ρ).toReal
      rw [← he]
      exact ENNReal.toReal_nonneg
    have hI0 : 0 ≤ I k := canonicalFisher_nonneg F n ξ V j k
    have hRE : R = (1/32:ℝ)^2/128*I k+ξ*K := rfl
    have hR : 0 ≤ R := by rw [hRE]; positivity
    have hLo' : (K+R)/4 ≤ Hsharp j k-X := hLo j k hs
    have hHi' : Hsharp j k-X ≤ 2*(K+R) := hHi j k hs
    constructor <;> linarith only [hLo',hHi',hX,hK,hI0,hR,hHeq,hRE,mul_le_of_le_one_left hK hξ₁]
  refine ⟨?_,hS.mono fun _ h => h.1⟩
  refine ((hH.add (canonicalFisher_integrable_on_history F n ξ hV hVL j)).const_mul 4).mono'
    (hSM j).aestronglyMeasurable ?_
  filter_upwards [hS] with k hk
  rw [Real.norm_of_nonneg hk.1]
  exact hk.2

def signedSourceDropBudget (F : Frame p q L (Space d)) (n : ℕ) (ξ eps : ℝ)
    (V : Space d→ℝ) (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (j : ℕ) (k : Fin j→ℝ) : ℝ :=
  4*(eps^2*(1+(sourcePhaseEntropy F n ξ j (gibbs V) k).toReal)+Hsharp j k-
    (∫ s, Hsharp (j+1) (appendScalar j (k,s)) ∂lengthScalarLaw)-
    ξ*(∫ s, historyMeanGap F n ξ j V (k,s) ∂lengthScalarLaw))-
  sourceRegularizer F n ξ V (1/32) j k

theorem actual_source_edrop_finite [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n : ℕ) {ξ eps : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (π : Measure (Space d)) [IsProbabilityMeasure π]
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {M : NNReal}
    (hVL : LipschitzWith M (fderiv ℝ V)) (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j))
    (hLo : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k)/4 ≤
        Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k)
    (hHi : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k ≤
        2*(sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k))
    (j : ℕ) (hIn : (∫⁻ k, sourcePhaseEntropy F n ξ j (gibbs V) k ∂pastLaw j) ≠ ⊤)
    (hExt : ∀ᵐ k ∂pastLaw j,
      (∫⁻ s, preNoiseEntropy F n ξ π j (k,s) ∂lengthScalarLaw)+
        ENNReal.ofReal (-signedSourceDropBudget F n ξ eps V Hsharp j k) ≤
      (∫⁻ s, sourcePhaseEntropy F n ξ (j+1) (gibbs V) (appendScalar j (k,s)) ∂lengthScalarLaw)+
        ENNReal.ofReal (signedSourceDropBudget F n ξ eps V Hsharp j k)) :
    (∫⁻ z, preNoiseEntropy F n ξ π j z ∂(lengthParametersLaw j)) ≠ ⊤ ∧
    ∀ᵐ k ∂pastLaw j,
      (∫ s, Hsharp (j+1) (appendScalar j (k,s)) ∂lengthScalarLaw)-Hsharp j k+
        (sourceRegularizer F n ξ V (1/32) j k+
          (∫ s, (preNoiseEntropy F n ξ π j (k,s)).toReal-
            (sourcePhaseEntropy F n ξ (j+1) (gibbs V) (appendScalar j (k,s))).toReal
            ∂lengthScalarLaw))/4+
        ξ*(∫ s, historyMeanGap F n ξ j V (k,s) ∂lengthScalarLaw) ≤
        eps^2*(1+(sourcePhaseEntropy F n ξ j (gibbs V) k).toReal) := by
  let μ := pastLaw j
  let ν := lengthScalarLaw
  let ρ := gibbs V
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  let A := preNoiseEntropy F n ξ π j
  let B := sourcePhaseEntropy F n ξ (j+1) ρ ∘ appendScalar j
  let c := signedSourceDropBudget F n ξ eps V Hsharp j
  let H := fun k => (sourcePhaseEntropy F n ξ j ρ k).toReal
  let cU := fun k => 4*(eps^2*(1+H k)+Hsharp j k)
  have hOut := actual_output_phase_entropy_integrated_finite F n hξ j hV hVL hIV
  have hHn := sourcePhaseEntropy_measurable F n ξ (j+1) ρ
  have hHP := appendScalar_measurePreserving j
  have hBM : Measurable B := hHn.comp hHP.measurable
  have hBF : (∫⁻ z, B z ∂(μ.prod ν)) ≠ ⊤ := by
    have hM := lintegral_map (μ:=μ.prod ν) hHn hHP.measurable
    rw [hHP.map_eq] at hM
    change (∫⁻ z, sourcePhaseEntropy F n ξ (j+1) ρ (appendScalar j z) ∂(μ.prod ν)) ≠ ⊤
    rw [← hM]
    exact hOut
  have hs := sourceSharp_integrable F n hξ.le hξ₁ hV hVL hIV Hsharp hSM hLo hHi j hIn
  have hs' := sourceSharp_integrable F n hξ.le hξ₁ hV hVL hIV Hsharp hSM hLo hHi (j+1) hOut
  have hSset := measurableSet_le (measurable_const : Measurable (fun _ : (Fin j→ℝ)×ℝ => (0:ℝ)))
    ((hSM (j+1)).comp hHP.measurable)
  have hSmap := hs'.2
  rw [← hHP.map_eq] at hSmap
  have hSp := (Measure.ae_prod_iff_ae_ae hSset).1
    (ae_of_ae_map hHP.measurable.aemeasurable hSmap)
  have hPosB (k : Fin j→ℝ) : 0 ≤ ∫ s, historyMeanGap F n ξ j V (k,s) ∂ν :=
    integral_nonneg fun s => historyMeanGap_nonnegative F n ξ j hξ.le hV.continuous hm hSC (k,s)
  have hCu : c ≤ᵐ[μ] cU := by
    filter_upwards [hSp,ae_lt_top (sourcePhaseEntropy_measurable F n ξ j ρ) hIn] with k hk hf
    have hSharpNext : 0 ≤ ∫ s, Hsharp (j+1) (appendScalar j (k,s)) ∂ν := integral_nonneg_of_ae hk
    let P := pastKernel F n ξ j k
    let : IsProbabilityMeasure P := (pastKernel_markov F n ξ j).isProbabilityMeasure k
    have hf' : klDiv P (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := hf.ne
    have hK : 0 ≤ sourceMomentumEntropy F n ξ j ρ k := by
      change 0 ≤ (klDiv P (ρ.prod (stdGaussian (Space d)))).toReal-(klDiv P.fst ρ).toReal
      rw [← (phase_conditional_entropy_eq P ρ (stdGaussian (Space d)) hf').2.2]
      exact ENNReal.toReal_nonneg
    have hR : 0 ≤ sourceRegularizer F n ξ V (1/32) j k := by
      unfold sourceRegularizer
      exact add_nonneg (mul_nonneg (by norm_num) (canonicalFisher_nonneg F n ξ V j k))
        (mul_nonneg hξ.le hK)
    unfold c cU signedSourceDropBudget
    linarith only [hSharpNext,hR,mul_nonneg hξ.le (hPosB k)]
  have hHI : Integrable H μ := integrable_toReal_of_lintegral_ne_top
    (sourcePhaseEntropy_measurable F n ξ j ρ).aemeasurable hIn
  have hCuI : Integrable cU μ :=
    ((((integrable_const 1).add hHI).const_mul (eps^2)).add hs.1).const_mul 4
  have hCu0 : 0 ≤ᵐ[μ] cU := by
    filter_upwards [hs.2] with k hk
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one ENNReal.toReal_nonneg)) hk)
  have hcF : (∫⁻ k, ENNReal.ofReal (c k) ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono_ae (hCu.mono fun _ h => ENNReal.ofReal_le_ofReal h))
    rw [← ofReal_integral_eq_lintegral_ofReal hCuI hCu0]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hAF,hD⟩ := signed_budget_finite_and_real (preNoiseEntropy_measurable F n ξ π j) hBM hBF hcF hExt
  refine ⟨?_,?_⟩
  · rwa [lengthParametersLaw_product]
  · filter_upwards [hD] with k hk
    have hd := hk.2.2
    unfold c signedSourceDropBudget at hd
    change (∫ s, (preNoiseEntropy F n ξ π j (k,s)).toReal-
      (sourcePhaseEntropy F n ξ (j+1) (gibbs V) (appendScalar j (k,s))).toReal
      ∂lengthScalarLaw) ≤ _ at hd
    linarith only [hd]

end
end ColdStartV13.KineticActualExtendedDrop

#print axioms ColdStartV13.KineticActualExtendedDrop.actual_source_edrop_finite

#assert_standard_axioms ColdStartV13.KineticActualExtendedDrop.actual_source_edrop_finite
