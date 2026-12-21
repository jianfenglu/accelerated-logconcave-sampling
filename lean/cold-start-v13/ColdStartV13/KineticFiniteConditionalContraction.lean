import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticSourceClockFamily
import ColdStartV13.KineticActualConditionalContraction

/-! Realize the conditional Wasserstein-current contraction on the original
independent length tape; Hsharp and its comparisons are the input
Proposition (step), not a new entropy estimate. -/
namespace ColdStartV13.KineticFiniteConditionalContraction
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
open ColdStartV13.KineticActualConditionalContraction ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.KineticCanonicalFisherHistory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

/-- Manuscript Lemma (kinetic) on the original length tape. The field
hDrop is exactly (edrop), with the literal H, R, E_s G_s and E_s B_J.
The sole extra finiteness gate is integrated pre-noise phase KL. -/
theorem actual_finite_conditional_current_contraction [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n N : ℕ) {ξ : ℝ}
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
      ∀ j < N, (∫⁻ z, preNoiseEntropy F n ξ (gibbs W) j z ∂(lengthParametersLaw j)) ≠ ⊤)
    (hDrop : letI : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
      ∀ j < N, ∀ᵐ k ∂pastLaw j,
      (∫ s, Hsharp (j+1) (appendScalar j (k,s)) ∂lengthScalarLaw)-Hsharp j k+
        (sourceRegularizer F n ξ V (1/32) j k+
        (∫ s, (preNoiseEntropy F n ξ (gibbs W) j (k,s)).toReal-
          (sourcePhaseEntropy F n ξ (j+1) (gibbs V) (appendScalar j (k,s))).toReal
          ∂lengthScalarLaw))/4+
        ξ*(∫ s, historyMeanGap F n ξ j V (k,s) ∂lengthScalarLaw) ≤
        eps^2*(1+(sourcePhaseEntropy F n ξ j (gibbs V) k).toReal)) :
    ∃ C : ClockFamily d,
      let E := sourceKineticEnergy F n ξ V C (1/32) Hsharp
      (∀ j, Measurable (E j)) ∧
      (∀ j ≤ N, Integrable (E j) (pastLaw j) ∧
        ∀ᵐ k ∂pastLaw j, (sourcePhaseEntropy F n ξ j (gibbs V) k ≠ ⊤) ∧
          Hsharp j k/2 ≤ E j k ∧ E j k ≤ 2*Hsharp j k ∧
          0 ≤ E j k ∧ (sourcePhaseEntropy F n ξ j (gibbs V) k).toReal ≤ 8*E j k) ∧
      ∀ j < N,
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
  have hF (j : ℕ) (hj : j ≤ N) : ∀ᵐ k ∂pastLaw j, sourcePhaseEntropy F n ξ j ρ k ≠ ⊤ := by
    cases j with
    | zero =>
      exact Eventually.of_forall (sourcePhaseEntropy_zero_finite F n ξ hW ha hκ hlo hhi hTarget)
    | succ j =>
      have hf := ne_top_of_le_ne_top (hA j (Nat.lt_of_succ_le hj))
        (phaseEntropy_integrated_succ F n hξ.le hW hIW hIV hm₀ hSC₀ hTarget j)
      exact (ae_lt_top (sourcePhaseEntropy_measurable F n ξ (j+1) ρ) hf).mono fun _ h => ne_of_lt h
  have hStep (j : ℕ) (hj : j < N) : ∀ᵐ k ∂pastLaw j,
      (Hsharp j k/2 ≤ E j k ∧ E j k ≤ 2*Hsharp j k) ∧
      (∫ s, E (j+1) (appendScalar j (k,s)) ∂lengthScalarLaw) ≤ (1-ξ/131072)*E j k+2*eps^2 ∧
      (∀ᵐ s ∂lengthScalarLaw, 0 ≤ E (j+1) (appendScalar j (k,s)) ∧
        E (j+1) (appendScalar j (k,s)) ≤ 4*(A j (k,s)).toReal) := by
    filter_upwards [past_scalar_supported j,hF j hj.le,
      preNoise_finite_fresh F n ξ π j (hA j hj),
      (historyMeanGap_integrable_fresh F n ξ j hV hm hSC hVL).2,hDrop j hj] with k hS hFin hAf hB hD
    obtain ⟨h,hk⟩ := supportedClocks_realize_prefix j (a:=(k,0)) ⟨hS,le_rfl⟩
    change pastLengths j h = k at hk
    subst k
    exact (actual_length_fibre_contraction F n hξ hξ₁ π hV hIV hTarget hm hSC hVL hP₂ hNorm
      (fun b hb => preshifted_source_reference hW hIW hm₀ hSC₀ hb) hε hη.le hη₁ hη₂
      C hC hPlan Hsharp hSM hLo hHi j h hFin hAf hB hD).2
  have hSucc (j : ℕ) (hj : j < N) : Integrable (E (j+1)) (pastLaw (j+1)) := by
    let μ := (pastLaw j).prod lengthScalarLaw
    let f := E (j+1) ∘ appendScalar j
    have hApp := appendScalar_measurePreserving j
    have hMeas : Measurable f := (hEM (j+1)).comp hApp.measurable
    have hAM := preNoiseEntropy_measurable F n ξ π j
    have hi : Integrable (fun z => (A j z).toReal) μ := by
      apply integrable_toReal_of_lintegral_ne_top hAM.aemeasurable
      simpa only [lengthParametersLaw_product] using hA j hj
    have hs : MeasurableSet {z | 0 ≤ f z ∧ f z ≤ 4*(A j z).toReal} :=
      (measurableSet_le measurable_const hMeas).inter
        (measurableSet_le hMeas (hAM.ennreal_toReal.const_mul 4))
    have hB := (Measure.ae_prod_iff_ae_ae hs).mpr ((hStep j hj).mono fun _ hj => hj.2.2)
    have hP : Integrable f μ := by
      refine (hi.const_mul 4).mono' hMeas.aestronglyMeasurable ?_
      filter_upwards [hB] with z hz
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2
    rw [← hApp.map_eq]
    exact (integrable_map_measure (hEM (j+1)).aestronglyMeasurable hApp.measurable.aemeasurable).2 hP
  have hI (j : ℕ) (hj : j ≤ N) : Integrable (E j) (pastLaw j) := by
    cases j with
    | zero =>
      have hEq : E 0 = fun _ => E 0 (fun _ => 0) := by
        funext k
        exact congrArg (E 0) (Subsingleton.elim _ _)
      rw [hEq]
      exact integrable_const _
    | succ j => exact hSucc j (Nat.lt_of_succ_le hj)
  refine ⟨C,hEM,?_,?_⟩
  · intro j hj
    refine ⟨hI j hj,?_⟩
    filter_upwards [past_scalar_supported j,hF j hj] with k hS hFin
    let hx := sourcePositionEntropy F n ξ j ρ k
    let K := sourceMomentumEntropy F n ξ j ρ k
    let R := sourceRegularizer F n ξ V ell j k
    let μ := pastKernel F n ξ j k
    let : IsProbabilityMeasure μ := (pastKernel_markov F n ξ j).isProbabilityMeasure k
    have hK : 0 ≤ K := by
      have hf : klDiv μ (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := hFin
      have hex := (phase_conditional_entropy_eq μ ρ (stdGaussian (Space d)) hf).2.2
      change 0 ≤ (klDiv μ (ρ.prod (stdGaussian (Space d)))).toReal-(klDiv μ.fst ρ).toReal
      rw [← hex]
      exact ENNReal.toReal_nonneg
    have hx₀ : 0 ≤ hx := ENNReal.toReal_nonneg
    have hR : 0 ≤ R := by
      change 0 ≤ ell^2/128*canonicalFisher F n ξ V j k+ξ*K
      exact add_nonneg (mul_nonneg (by positivity) (canonicalFisher_nonneg F n ξ V j k))
        (mul_nonneg hξ.le hK)
    have hh : (K+R)/4 ≤ Hsharp j k-hx := hLo j k hS
    have hE := normalized_current_bound
      (q := avg (ell^2/ξ) (fun u => sourceHistoryClockCurrent F n ξ j (C j) ell (k,u))) hξ hx₀ hK
    have hg := abs_le.mp hE
    have hs : E j k = Hsharp j k+ξ*normalizedSourceClock F n ξ V C ell j k/2048 := rfl
    change -(hx+K) ≤ ξ*normalizedSourceClock F n ξ V C ell j k ∧
      ξ*normalizedSourceClock F n ξ V C ell j k ≤ hx+K at hg
    have heq : (sourcePhaseEntropy F n ξ j ρ k).toReal = hx+K := by
      unfold hx K sourceMomentumEntropy
      ring
    refine ⟨hFin,?_,?_,?_,?_⟩ <;> linarith only [hh,hR,hx₀,hK,hg.1,hg.2,hs,heq]
  · intro j hj
    exact source_length_mean_to_condExp j (hEM (j+1)) (hSucc j hj)
      (fun k => (1-ξ/131072)*E j k+2*eps^2) ((hStep j hj).mono fun _ hs => hs.2.1)

end
end ColdStartV13.KineticFiniteConditionalContraction

#print axioms ColdStartV13.KineticFiniteConditionalContraction.actual_finite_conditional_current_contraction

#assert_standard_axioms ColdStartV13.KineticFiniteConditionalContraction.actual_finite_conditional_current_contraction
