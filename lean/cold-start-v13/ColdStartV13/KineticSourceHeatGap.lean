import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticExtraHeat
import ColdStartV13.KineticIntermediateFisher
import ColdStartV13.KineticSourceHeatRule

/-! The source first entropy gap: the additional observation smoothing
spends only the retained intermediate Fisher energy. -/
namespace ColdStartV13.KineticSourceHeatGap
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.V13HeatRuleFiniteMoment ColdStartV13.V13HeatRule
open ColdStartV13.ComparisonRefreshLink ColdStartV13.TwoNoiseDissipation ColdStartV13.HeatConditionalDissipation
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature
open ColdStartV13.ExponentialSquareMoment
open ColdStartV13.KineticExtraHeat ColdStartV13.KineticIntermediateFisher
open ColdStartV13.KineticSourceHeatRule
open ColdStartV13.HeatRuleMoments
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

/-- The manuscript's constants in the inequality following the fixed
variance current: ξ(A−h)≤6G. -/
theorem heat_gap_arith {ξ ell b u A K I h G : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hb : 0 < b) (hell : 0 ≤ ell)
    (hb₀ : ell/2 ≤ b) (hu : ξ*u ≤ ell^2) (hI : 0 ≤ I)
    (hG₀ : 0 ≤ G) (hK : ξ*K ≤ G)
    (hP : b^2/2*I ≤ G) (hGap : A-h ≤ G+K+u/2*I) :
    ξ*(A-h) ≤ 6*G := by
  have hℓ : ell^2 ≤ 4*b^2 := by nlinarith
  have h₁ : ξ*G ≤ G := by simpa using mul_le_mul_of_nonneg_right hξ₁ hG₀
  have h₂ : ξ*u ≤ 4*b^2 := hu.trans hℓ
  have h₃ := mul_le_mul_of_nonneg_right h₂ hI
  have h₄ := mul_le_mul_of_nonneg_left hGap hξ.le
  linarith only [h₁,hK,hP,h₃,h₄]

private theorem moment_id_memLp_two {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) (hM : HasMoment μ) : MemLp (id : E→E) 2 μ := by
  obtain ⟨a,ha,hI⟩ := hM
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  refine (hI.const_mul a⁻¹).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [id_eq,Real.norm_of_nonneg (sq_nonneg _)]
  have h := Real.add_one_le_exp (a*‖z‖^2)
  have h'' := mul_le_mul_of_nonneg_left (show a*‖z‖^2 ≤ Real.exp (a*‖z‖^2) by linarith) (inv_nonneg.mpr ha.le)
  rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at h''


private theorem exp_tails_memLp_four {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} (hM : HasMoment μ) : MemLp (id : E→E) 4 μ := by
  obtain ⟨a,ha,hi⟩ := hM
  let b := a/2
  have hb : 0 < b := by unfold b; positivity
  have hI : Integrable (fun x : E => ‖x‖^4) μ := by
    apply (hi.const_mul ((b⁻¹)^2)).mono' (continuous_norm.pow 4).aestronglyMeasurable
    filter_upwards with x
    change ‖‖x‖^4‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have hu : 0 ≤ b*‖x‖^2 := by positivity
    have he : b*‖x‖^2 ≤ Real.exp (b*‖x‖^2) := by linarith [Real.add_one_le_exp (b*‖x‖^2)]
    have hSq := pow_le_pow_left₀ hu he 2
    rw [← Real.exp_nat_mul] at hSq
    have hSc := mul_le_mul_of_nonneg_left hSq (sq_nonneg (b⁻¹))
    convert hSc using 1
    · field_simp
    · congr 2
      push_cast
      unfold b
      ring
  exact (integrable_norm_rpow_iff continuous_id.aestronglyMeasurable
    (show (4:ℝ≥0∞) ≠ 0 by norm_num) (by norm_num)).mp (by simpa using hI)

variable {p d : ℕ} {q L : ℝ} [Nontrivial (Space d)]

/-- Specialize the scalar gap bookkeeping to the exact two-noise source
measures, including the genuine position intermediate score. -/
theorem actual_source_heat_gap (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hist : ℕ→ℝ×ℝ) (j : ℕ)
    {U : Space d→ℝ} {m L' ell u : ℝ} (hell : 0 ≤ ell)
    (hm : 0 < m) (hmL : m ≤ L') (hU : ContDiff ℝ 1 U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hSC : StrongConvexOn Set.univ m U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L'*‖x-y‖)
    (hQ : MemLp id 2 (gibbs U)) (hu : 0 ≤ u) (huw : ξ*u ≤ ell^2) :
    let Λ := actualShiftedPhase F n ξ hist j
    let Δ := phaseLaw F n ξ hist (j+1)
    let b := length (hist j).1 (hist j).2
    let t := b^2
    let Q := gibbs U
    let q := heatLaw Q t
    let Imid := intermediatePositionEnergy Λ t Q
    let K := (klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal
    let As := klDiv Λ (Q.prod (stdGaussian (Space d)))
    let H := klDiv Δ (q.prod (stdGaussian (Space d)))
    let G := As.toReal-H.toReal
    let h := (klDiv (heatLaw Δ.fst u) (heatLaw q u)).toReal
    ell/2 ≤ b → As ≠ ⊤ →
      0 ≤ G ∧ ξ*K ≤ G ∧ t/2*Imid ≤ G ∧ ξ*(As.toReal-h) ≤ 6*G := by
  intro Λ Δ b t Q q Imid K As H G h hb hAs
  let : IsProbabilityMeasure Q := gibbs_probability hIU
  let : IsProbabilityMeasure Δ := (phaseLaw_hasMoment F n ξ hist (j+1)).1
  let : IsProbabilityMeasure q := isProbabilityMeasure_heatLaw Q t
  have hb' : 0 < b := length_pos _ _
  have ht : 0 < t := sq_pos_of_pos hb'
  have hImid : 0 ≤ Imid := by unfold Imid intermediatePositionEnergy; positivity
  have hRule := actual_phase_heat_rule F n hξ.le hist j hell hU.continuous hIU hm.le hSC hb hAs
  obtain ⟨hR,hD⟩ := hRule
  let κ := (Λ.map Prod.swap).condKernel
  let mid := positionAfter (Λ.map Prod.swap).fst κ t
  let J := ENNReal.ofReal (ξ/(1+ξ))*klDiv mid (mid.fst.prod (stdGaussian (Space d)))
  let D := ENNReal.ofReal (t/2*Imid)+J
  change H+D ≤ As at hD
  change _ ≤ D at hR
  have hZ := finite_entropy_drop_of_extended hAs hR hD
  have hHle : H ≤ As := (le_add_right (le_refl H)).trans hD
  have hHf : H ≠ ⊤ := ne_top_of_le_ne_top hAs hHle
  have hG : 0 ≤ G := sub_nonneg.2 (ENNReal.toReal_mono hAs hHle)
  have hK : ξ*K ≤ G := by
    have hkE := (le_add_left (le_refl (ENNReal.ofReal ξ *
      klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))))).trans hR
    have hDf := ne_top_of_le_ne_top hAs ((le_add_left (le_refl _)).trans hD)
    have hkR := ENNReal.toReal_mono hDf hkE
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hξ.le] at hkR
    exact hkR.trans hZ.2
  have hP : t/2*Imid ≤ G := by
    have hpE : ENNReal.ofReal (t/2*Imid) ≤ D := le_add_right (le_refl _)
    have hDf := ne_top_of_le_ne_top hAs ((le_add_left (le_refl _)).trans hD)
    have hpR := ENNReal.toReal_mono hDf hpE
    rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg ht.le (by norm_num)) hImid)] at hpR
    exact hpR.trans hZ.2
  let : IsProbabilityMeasure (phaseLaw F n ξ hist j) := (phaseLaw_hasMoment F n ξ hist j).1
  obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F n (hist j).1 (hist j).2
  have hMΛ : HasMoment Λ := beforeNoiseLaw_hasMoment
    (phaseLaw_hasMoment F n ξ hist j).2 (baseLaw_exponential p (n+1) d) b hW
  have hΛ2 := moment_id_memLp_two Λ hMΛ
  have hXL : MemLp (Prod.fst : Space d×Space d→Space d) 2 Λ :=
    hΛ2.norm.mono' continuous_fst.aestronglyMeasurable (Filter.Eventually.of_forall fun z => le_max_left _ _)
  have hQscore := heatLogScore_lipschitz hU.continuous hIU hm.le hSC ht
  have hI := intermediate_marginal_fisher_le Λ hXL Q ht hQscore
  have hLX : HasMoment Λ.fst := map_lipschitz (projection_lipschitz (E:=Space d) (Space d)).1 hMΛ
  have hMom4 : MemLp (id : Space d→Space d) 4 Λ.fst := by
    exact exp_tails_memLp_four hLX
  have hΔPos : Δ.fst = heatLaw Λ.fst t := noisyPhase_position Λ hb'.le ξ
  have hGap' : As.toReal-h ≤ G+K+u/2*Imid :=
    physical_gap_of_positionFisher Δ Λ.fst hMom4 (A_s:=As.toReal) hm hmL ht hu hSC
      (hU.differentiable (by norm_num)) hLip hIU hQ hΔPos hHf hI
  exact ⟨hG,hK,hP,heat_gap_arith hξ hξ₁ hb' hell hb huw hImid hG hK hP hGap'⟩

end
end ColdStartV13.KineticSourceHeatGap

#print axioms ColdStartV13.KineticSourceHeatGap.actual_source_heat_gap

#assert_standard_axioms ColdStartV13.KineticSourceHeatGap.actual_source_heat_gap
