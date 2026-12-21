import ColdStartV13.VisitObservedPhaseDensityEnvelope
import ColdStartV13.VisitObservedGaussianLower
import ColdStartV13.ScheduledComparisonLaw
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.VisitObservedPhaseTwoSided
open MeasureTheory Set WithLp
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitObservedPhaseDensityEnvelope ColdStartV13.VisitObservedGaussianLower
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.HeatDensitySourceTail ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem two_sided_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : E ≃L[ℝ] F) (f : F → ℝ) {C c L b j : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hL : 0 < L) (hb : 0 < b) (hj : 0 < j)
    (hTop : ∀ y, f y ≤ C*Real.exp (-c*‖y‖^2))
    (hLow : ∀ y, L*Real.exp (-b*‖y‖^2) ≤ f y) :
    ∃ C' c' L' b' : ℝ, 0 < C' ∧ 0 < c' ∧ 0 < L' ∧ 0 < b' ∧
      (∀ y, j*f (W y) ≤ C'*Real.exp (-c'*‖y‖^2)) ∧
      (∀ y, L'*Real.exp (-b'*‖y‖^2) ≤ j*f (W y)) := by
  let A := 1+‖W.toContinuousLinearMap‖
  let B := 1+‖W.symm.toContinuousLinearMap‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨j*C,c/B^2,j*L,b*A^2,by positivity,by positivity,by positivity,by positivity,?_,?_⟩
  · intro y
    have h : ‖y‖ ≤ B*‖W y‖ := by
      have q := W.symm.toContinuousLinearMap.le_opNorm (W y)
      simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at q
      exact q.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    have hh : ‖y‖^2 / B^2 ≤ ‖W y‖^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simpa only [mul_pow,mul_comm] using pow_le_pow_left₀ (norm_nonneg _) h 2
    calc
      j*f (W y) ≤ j*(C*Real.exp (-c*‖W y‖^2)) := mul_le_mul_of_nonneg_left (hTop _) hj.le
      _ ≤ j*(C*Real.exp (-(c/B^2)*‖y‖^2)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ hC.le) hj.le
        apply Real.exp_le_exp.mpr
        calc
          -c*‖W y‖^2 ≤ -c*(‖y‖^2/B^2) := mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hc.le)
          _ = _ := by ring
      _ = _ := by ring
  · intro y
    have h : ‖W y‖ ≤ A*‖y‖ := (W.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    have hh := pow_le_pow_left₀ (norm_nonneg (W y)) h 2
    calc
      j*L*Real.exp (-(b*A^2)*‖y‖^2) = j*(L*Real.exp (-b*(A*‖y‖)^2)) := by rw [mul_pow]; ring
      _ ≤ j*(L*Real.exp (-b*‖W y‖^2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hb.le))) hL.le) hj.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLow _) hj.le

/-- The actual retained position/momentum density after the real refresh
has both Gaussian bounds, in addition to the previously verified
pointwise polynomial score bound. No tail assumption on that density. -/
theorem actual_observed_two_sided {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    let b := length (history j).1 (history j).2
    let σ := Real.sqrt (1-β^2)
    let η := Real.sqrt (1-β^2/(1+ξ))
    let W := observationWhiteEquiv (E:=Space d) (length_pos (history j).1 (history j).2)
      (physical_observation_variance hξ hβ hβ1).1
    let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    let ρ := prior.map (latentWhite b ξ β η)
    let f := fun x => |W.toContinuousLinearMap.det| * density ρ 1 (W x)
    (momentumObservedLaw (phaseLaw F depth ξ history (j+1)) β σ).map (WithLp.toLp 2) =
      densityLaw volume f ∧
    ContDiff ℝ 2 f ∧ (∀ y, 0 < f y) ∧
    (∃ C > (0:ℝ), ∀ y, ‖fderiv ℝ f y‖ ≤ C*(1+‖y‖)*f y) ∧
    ∃ C c D e : ℝ, 0 < C ∧ 0 < c ∧ 0 < D ∧ 0 < e ∧
      (∀ y, f y ≤ C*Real.exp (-c*‖y‖^2)) ∧
      (∀ y, D*Real.exp (-e*‖y‖^2) ≤ f y) := by
  intro b σ η W prior ρ f
  have hF := actual_observed_phase_density_envelope F depth hξ history j hβ hβ1
  refine ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2,?_⟩
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hImp⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hImp
  have hPM : HasMoment prior := beforeNoiseLaw_hasMoment (phaseLaw_hasMoment F depth ξ history j).2
    (baseLaw_exponential rows (depth+1) d) b hImp
  let U := WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)
  let J : (Space d×Space d) →L[ℝ] Joint (Space d) :=
    U.symm.toContinuousLinearMap.comp
      ((b⁻¹ • ContinuousLinearMap.fst ℝ (Space d) (Space d)).prod
      ((η⁻¹*β*(Real.sqrt (1+ξ))⁻¹) • ContinuousLinearMap.snd ℝ (Space d) (Space d)))
  have hJ : (J : (Space d×Space d) → Joint (Space d)) = latentWhite b ξ β η := by
    funext z
    rfl
  have hJL : LipschitzWith ‖J‖₊ (latentWhite (E:=Space d) b ξ β η) := hJ ▸ J.lipschitzWith
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hJL.continuous.measurable.aemeasurable).2
    inferInstance
  have hM : HasMoment ρ := map_lipschitz hJL hPM
  obtain ⟨a,ha,hA⟩ := hM
  obtain ⟨C,c,hC,hc,hUp⟩ := gaussian_upper_of_exponential_moment ρ ha zero_lt_one hA
  obtain ⟨D,e,hD,he,hLo⟩ := gaussian_lower ρ zero_lt_one
  have hdet : W.toContinuousLinearMap.det ≠ 0 := by
    change LinearMap.det W.toLinearEquiv.toLinearMap ≠ 0
    simpa only [LinearEquiv.coe_det] using (W.toLinearEquiv.det).ne_zero
  exact two_sided_linear W (density ρ 1) hC hc hD he (abs_pos.mpr hdet) hUp hLo

#print axioms actual_observed_two_sided
end
end ColdStartV13.VisitObservedPhaseTwoSided

#assert_standard_axioms ColdStartV13.VisitObservedPhaseTwoSided.actual_observed_two_sided
