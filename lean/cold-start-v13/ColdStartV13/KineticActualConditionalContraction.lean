import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticSourceClockFamily
import ColdStartV13.KineticActualHistoryAveraging
import ColdStartV13.KineticPreNoiseGibbsRef
import ColdStartV13.KineticConditionalHistoryClock
import ColdStartV13.ModerateInitializationEntropy

/-! Realize the conditional Wasserstein-current contraction on the original
independent length tape; Hsharp and its comparisons are the input
Proposition (step), not a new entropy estimate. -/
namespace ColdStartV13.KineticActualConditionalContraction
open Set Filter MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonMixedMoment
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.PhysicalLengthReplay ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.KineticSourceHistoryParam ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.KineticConditionalHistoryClock ColdStartV13.KineticPreNoiseGibbsRef
open ColdStartV13.KineticSourceClockFamily ColdStartV13.KineticSourceClockSelector
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.KineticSourceHeatRule
open ColdStartV13.KineticVariance ColdStartV13.KineticHistoryVarianceAverage
open ColdStartV13.KineticRandomNormalization ColdStartV13.Lyapunov
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonEntropySchedule
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatLawSemigroup
open ColdStartV13.GibbsCurvature ColdStartV13.ExactLMCMixing
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem sourceKineticEnergy_measurable (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) {V : Space d→ℝ} (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (C : ClockFamily d) (hC : ∀ j, IsMarkovKernel (C j)) (ell : ℝ)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j)) (j : ℕ) :
    Measurable (sourceKineticEnergy F n ξ V C ell Hsharp j) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsMarkovKernel (C j) := hC j
  have hA := measurable_history_avg (sourceHistoryClockCurrent_measurable F n ξ j (C j) ell)
    (show 0 ≤ ell^2/ξ by positivity)
  have hX := sourcePositionEntropy_measurable F n ξ j (gibbs V)
  have hK := sourceMomentumEntropy_measurable F n ξ j (gibbs V)
  unfold sourceKineticEnergy normalizedSourceClock normalizedCurrent unitClip energy
  fun_prop

theorem sourcePhaseEntropy_zero_finite (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    {W V : Space d→ℝ} (hW : Continuous W) {a κ : ℝ} (ha : 0 < a) (hκ : 1 ≤ κ)
    (hlo : ∀ x, quadratic (a/κ) x ≤ W x) (hhi : ∀ x, W x ≤ quadratic a x)
    (hTarget : heatLaw (gibbs W) 1 = gibbs V) (k : Fin 0→ℝ) :
    sourcePhaseEntropy F n ξ 0 (gibbs V) k ≠ ⊤ := by
  have hk : pastLengths 0 (fun _ => ((0:ℝ),(0:ℝ))) = k := Subsingleton.elim _ _
  rw [← hk,sourcePhaseEntropy,pastKernel_eq_frozenPhase]
  rw [← hTarget]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ModerateInitializationEntropy.initial_phase_entropy hW ha hκ hlo hhi).2

theorem output_phaseEntropy_le_preNoise [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {W V : Space d→ℝ} (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) volume)
    {m : ℝ} (hm : 0 < m) (hSC : StrongConvexOn univ m W)
    (hTarget : heatLaw (gibbs W) 1 = gibbs V) (j : ℕ) (h : ℕ→ℝ×ℝ) :
    letI : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
    sourcePhaseEntropy F n ξ (j+1) (gibbs V) (pastLengths (j+1) h) ≤
      preNoiseEntropy F n ξ (gibbs W) j (lengthParameters j h) := by
  let π := gibbs W
  let : IsProbabilityMeasure π := gibbs_probability hIW
  let b := length (h j).1 (h j).2
  have hb := (supported_realized (j+1) h (v:=0) le_rfl).1 (Fin.last j)
  change sampleLength (1/16) (h j).1 (h j).2 ∈ Ico (1/32:ℝ) (1/16) at hb
  have hb₁ : b ∈ Icc (1/64:ℝ) (1/32) := by
    constructor <;> dsimp [b,length] <;> linarith [hb.1,hb.2]
  let ρ₀ := heatLaw π (1-b^2)
  have hb0 : 0 ≤ b := (by norm_num : 0≤(1/64:ℝ)).trans hb₁.1
  have hb_le : b ≤ (1:ℝ) := hb₁.2.trans (by norm_num)
  have hb2 : b^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hb0 zero_le_one).2 hb_le
  have hE : heatLaw ρ₀ (b^2) = gibbs V := by
    unfold ρ₀
    rw [heatLaw_add π (sub_nonneg.mpr hb2) (sq_nonneg _)]
    convert hTarget using 2
    ring
  obtain ⟨U,m₁,L₁,hm₁,hmL,hu,hsc,hi,hUL,hP,hρ⟩ :=
    preshifted_source_reference hW hIW hm hSC hb₁
  have hA := (realizedEntropyComparisons F n ξ j h π (u:=0) le_rfl).1
  change preNoiseEntropy F n ξ π j (lengthParameters j h) =
    klDiv (actualShiftedPhase F n ξ h j) (ρ₀.prod (stdGaussian (Space d))) at hA
  rw [sourcePhaseEntropy,pastKernel_eq_frozenPhase,hA]
  by_cases hf : klDiv (actualShiftedPhase F n ξ h j) (ρ₀.prod (stdGaussian (Space d))) = ⊤
  · rw [hf]; exact le_top
  have hh : ρ₀ = gibbs U := hρ
  have ht : heatLaw (gibbs U) (b^2) = gibbs V := by rw [← hh]; exact hE
  have hhf : klDiv (actualShiftedPhase F n ξ h j) ((gibbs U).prod (stdGaussian (Space d))) ≠ ⊤ := by rw [← hh]; exact hf
  have hbb : (1/32:ℝ)/2 ≤ b := by norm_num at hb₁ ⊢; exact hb₁.1
  have hs := actual_phase_heat_rule F n hξ h j (ell:=1/32) (by norm_num)
    hu.continuous hi hm₁.le hsc hbb hhf
  have hc := hs.2
  change klDiv (phaseLaw F n ξ h (j+1))
    ((heatLaw (gibbs U) (b^2)).prod (stdGaussian (Space d))) + _ ≤ _ at hc
  rw [ht,← hh] at hc
  exact (le_add_right (le_refl _)).trans hc

theorem preNoise_finite_fresh (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (π : Measure (Space d)) [IsProbabilityMeasure π] (j : ℕ)
    (hA : (∫⁻ z, preNoiseEntropy F n ξ π j z ∂(lengthParametersLaw j)) ≠ ⊤) :
    ∀ᵐ k ∂pastLaw j,
      (∫⁻ s, preNoiseEntropy F n ξ π j (k,s) ∂lengthScalarLaw) ≠ ⊤ := by
  have hm := preNoiseEntropy_measurable F n ξ π j
  rw [lengthParametersLaw_product,lintegral_prod _ hm.aemeasurable] at hA
  exact (ae_lt_top hm.lintegral_prod_right' hA).mono fun _ h => ne_of_lt h

theorem phaseEntropy_integrated_succ [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {W V : Space d→ℝ} (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) {m : ℝ} (hm : 0 < m)
    (hSC : StrongConvexOn univ m W) (hTarget : heatLaw (gibbs W) 1 = gibbs V) (j : ℕ) :
    letI : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
    (∫⁻ k, sourcePhaseEntropy F n ξ (j+1) (gibbs V) k ∂(pastLaw (j+1))) ≤
      ∫⁻ z, preNoiseEntropy F n ξ (gibbs W) j z ∂(lengthParametersLaw j) := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hM₁ := sourcePhaseEntropy_measurable F n ξ (j+1) (gibbs V)
  have hM₂ := preNoiseEntropy_measurable F n ξ (gibbs W) j
  have hm₂ : Measurable (lengthParameters j) := (pastLengths_measurable j).prodMk
    (by unfold observedLengths; unfold ColdStartV13.VisitOuterArithmetic.sampleLength; fun_prop)
  change (∫⁻ k, sourcePhaseEntropy F n ξ (j+1) (gibbs V) k
    ∂(lengthPairTape.map (pastLengths (j+1)))) ≤
      ∫⁻ z, preNoiseEntropy F n ξ (gibbs W) j z ∂(lengthPairTape.map (lengthParameters j))
  rw [lintegral_map hM₁ (pastLengths_measurable (j+1)),lintegral_map hM₂ hm₂]
  exact lintegral_mono (output_phaseEntropy_le_preNoise F n hξ hW hIW hm hSC hTarget j)

/-- Manuscript Lemma (kinetic) on the original length tape. The field
hDrop is exactly (edrop), with the literal H, R, E_s G_s and E_s B_J.
The sole extra finiteness gate is integrated pre-noise phase KL. -/
theorem actual_conditional_current_contraction [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    {W V : Space d→ℝ} (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) volume)
    (hV : ContDiff ℝ 1 V) (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hTarget : heatLaw (gibbs W) 1 = gibbs V) {m₀ m : ℝ} {M : NNReal}
    (hm₀ : 0 < m₀) (hSC₀ : StrongConvexOn univ m₀ W)
    (hm : 0 < m) (hSC : StrongConvexOn univ m V) (hVL : LipschitzWith M (fderiv ℝ V))
    (hP₂ : MemLp id 2 (gibbs V)) (hNorm : ξ = (1/32:ℝ)*Real.sqrt m)
    {a κ eps : ℝ} (ha : 0 < a) (hκ : 1 ≤ κ)
    (hlo : ∀ x, quadratic (a/κ) x ≤ W x) (hhi : ∀ x, W x ≤ quadratic a x)
    (heps : 0 < eps) (hε : eps^2 ≤ ξ/524288)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j))
    (hLo : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k)/4 ≤
        Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k)
    (hHi : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k ≤
        2*(sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k))
    (hA : letI : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
      ∀ j, (∫⁻ z, preNoiseEntropy F n ξ (gibbs W) j z ∂(lengthParametersLaw j)) ≠ ⊤)
    (hDrop : letI : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
      ∀ j, ∀ᵐ k ∂pastLaw j,
      (∫ s, Hsharp (j+1) (appendScalar j (k,s)) ∂lengthScalarLaw)-Hsharp j k+
        (sourceRegularizer F n ξ V (1/32) j k+
        (∫ s, (preNoiseEntropy F n ξ (gibbs W) j (k,s)).toReal-
          (sourcePhaseEntropy F n ξ (j+1) (gibbs V) (appendScalar j (k,s))).toReal
          ∂lengthScalarLaw))/4+
        ξ*(∫ s, historyMeanGap F n ξ j V (k,s) ∂lengthScalarLaw) ≤
        eps^2*(1+(sourcePhaseEntropy F n ξ j (gibbs V) k).toReal)) :
    ∃ C : ClockFamily d, ∀ j,
      let E := sourceKineticEnergy F n ξ V C (1/32) Hsharp
      Integrable (E j) (pastLaw j) ∧
      (∀ᵐ k ∂pastLaw j, Hsharp j k/2 ≤ E j k ∧ E j k ≤ 2*Hsharp j k) ∧
      lengthPairTape[fun z => E (j+1) (pastLengths (j+1) z) |
        (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
        fun z => (1-ξ/131072)*E j (pastLengths j z)+2*eps^2 := by
  let π := gibbs W
  let ρ := gibbs V
  let : IsProbabilityMeasure π := gibbs_probability hIW
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  let ell : ℝ := 1/32
  have hell : 0 < ell := by norm_num [ell]
  let η := min (eps^4/m) ((eps^2*ell^2)/(ξ*8))
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : m*η ≤ eps^4 := by
    have hv : η ≤ eps^4/m := min_le_left _ _
    simpa only [mul_comm] using (le_div_iff₀ hm).mp hv
  have hη₂ : ξ*(8*η/ell^2) ≤ eps^2 := by
    have hv : η*(ξ*8) ≤ eps^2*ell^2 := (le_div_iff₀ (by positivity : 0<ξ*8)).mp (min_le_right _ _)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hell)).2
    rw [show ξ * (8 * η) = η * (ξ * 8) by ring]
    exact hv
  obtain ⟨C,hC,hPlan⟩ := exists_source_clock_family F n ξ ρ hP₂ hη
  let E := sourceKineticEnergy F n ξ V C ell Hsharp
  let A := fun j => preNoiseEntropy F n ξ π j
  have hEM (j : ℕ) : Measurable (E j) := sourceKineticEnergy_measurable F n hξ hIV C hC ell Hsharp hSM j
  have hF (j : ℕ) : ∀ᵐ k ∂pastLaw j, sourcePhaseEntropy F n ξ j ρ k ≠ ⊤ := by
    cases j with
    | zero =>
      exact Eventually.of_forall (sourcePhaseEntropy_zero_finite F n ξ hW ha hκ hlo hhi hTarget)
    | succ j =>
      have hf := ne_top_of_le_ne_top (hA j)
        (phaseEntropy_integrated_succ F n hξ.le hW hIW hIV hm₀ hSC₀ hTarget j)
      exact (ae_lt_top (sourcePhaseEntropy_measurable F n ξ (j+1) ρ) hf).mono fun _ h => ne_of_lt h
  have hStep (j : ℕ) : ∀ᵐ k ∂pastLaw j,
      (Hsharp j k/2 ≤ E j k ∧ E j k ≤ 2*Hsharp j k) ∧
      (∫ s, E (j+1) (appendScalar j (k,s)) ∂lengthScalarLaw) ≤ (1-ξ/131072)*E j k+2*eps^2 ∧
      (∀ᵐ s ∂lengthScalarLaw, 0 ≤ E (j+1) (appendScalar j (k,s)) ∧
        E (j+1) (appendScalar j (k,s)) ≤ 4*(A j (k,s)).toReal) := by
    filter_upwards [past_scalar_supported j,hF j,
      preNoise_finite_fresh F n ξ π j (hA j),
      (historyMeanGap_integrable_fresh F n ξ j hV hm hSC hVL).2,hDrop j] with k hS hFin hAf hB hD
    obtain ⟨h,hk⟩ := supportedClocks_realize_prefix j (a:=(k,0)) ⟨hS,le_rfl⟩
    change pastLengths j h = k at hk
    subst k
    exact (actual_length_fibre_contraction F n hξ hξ₁ π hV hIV hTarget hm hSC hVL hP₂ hNorm
      (fun b hb => preshifted_source_reference hW hIW hm₀ hSC₀ hb) hε hη.le hη₁ hη₂
      C hC hPlan Hsharp hSM hLo hHi j h hFin hAf hB hD).2
  have hSucc (j : ℕ) : Integrable (E (j+1)) (pastLaw (j+1)) := by
    let μ := (pastLaw j).prod lengthScalarLaw
    let f := E (j+1) ∘ appendScalar j
    have hApp := appendScalar_measurePreserving j
    have hMeas : Measurable f := (hEM (j+1)).comp hApp.measurable
    have hAM := preNoiseEntropy_measurable F n ξ π j
    have hi : Integrable (fun z => (A j z).toReal) μ := by
      apply integrable_toReal_of_lintegral_ne_top hAM.aemeasurable
      simpa only [lengthParametersLaw_product] using hA j
    have hs : MeasurableSet {z | 0 ≤ f z ∧ f z ≤ 4*(A j z).toReal} :=
      (measurableSet_le measurable_const hMeas).inter
        (measurableSet_le hMeas (hAM.ennreal_toReal.const_mul 4))
    have hB := (Measure.ae_prod_iff_ae_ae hs).mpr ((hStep j).mono fun _ hj => hj.2.2)
    have hP : Integrable f μ := by
      refine (hi.const_mul 4).mono' hMeas.aestronglyMeasurable ?_
      filter_upwards [hB] with z hz
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2
    rw [← hApp.map_eq]
    exact (integrable_map_measure (hEM (j+1)).aestronglyMeasurable hApp.measurable.aemeasurable).2 hP
  have hI (j : ℕ) : Integrable (E j) (pastLaw j) := by
    cases j with
    | zero =>
      have hEq : E 0 = fun _ => E 0 (fun _ => 0) := by
        funext k
        exact congrArg (E 0) (Subsingleton.elim _ _)
      rw [hEq]
      exact integrable_const _
    | succ j => exact hSucc j
  refine ⟨C,fun j => ⟨hI j,(hStep j).mono (fun _ hs => hs.1),?_⟩⟩
  exact source_length_mean_to_condExp j (hEM (j+1)) (hSucc j)
    (fun k => (1-ξ/131072)*E j k+2*eps^2) ((hStep j).mono fun _ hs => hs.2.1)

end
end ColdStartV13.KineticActualConditionalContraction

#print axioms ColdStartV13.KineticActualConditionalContraction.actual_conditional_current_contraction

#assert_standard_axioms ColdStartV13.KineticActualConditionalContraction.sourceKineticEnergy_measurable
#assert_standard_axioms ColdStartV13.KineticActualConditionalContraction.sourcePhaseEntropy_zero_finite
#assert_standard_axioms ColdStartV13.KineticActualConditionalContraction.output_phaseEntropy_le_preNoise
#assert_standard_axioms ColdStartV13.KineticActualConditionalContraction.preNoise_finite_fresh
#assert_standard_axioms ColdStartV13.KineticActualConditionalContraction.phaseEntropy_integrated_succ
#assert_standard_axioms ColdStartV13.KineticActualConditionalContraction.actual_conditional_current_contraction
