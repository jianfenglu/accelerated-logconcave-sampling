import ColdStartV13.ObservationVelocity

/-!
# Two-row Gaussian observation along any fixed gain direction

The signed amplitude may pass through zero. A fixed orthogonal change of
row coordinates reduces this path exactly to the scalar observation and an
independent unused standard Gaussian row.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.ObservationVelocity
open ColdStartV13.ForceMixing
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open scoped NNReal ENNReal

namespace ColdStartV13.RadialGainVelocity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
def frame (c d : ℝ) (h : c^2+d^2=1) : E × E ≃ᵐ E × E where
  toFun := rotate c d
  invFun := rotate c (-d)
  left_inv := rotate_inverse c d h
  right_inv := fun p => by
    simpa only [neg_neg] using rotate_inverse c (-d) (by simpa using h) p
  measurable_toFun := (rotate c d).continuous.measurable
  measurable_invFun := (rotate c (-d)).continuous.measurable

private theorem measurable_ratio (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g s : ℝ) : Measurable (likelihoodRatio μ x r g s) := by
  have hc : Continuous (fun p : E × E => weight (r*s) p.1 p.2) := by
    unfold weight
    exact Real.continuous_exp.comp (((continuous_snd.sub continuous_fst).norm.pow 2).neg.div_const _)
  have hW := hc.measurable
  have h' : Measurable (normalizer μ (r*s)) :=
    hW.stronglyMeasurable.integral_prod_right'.measurable
  unfold likelihoodRatio shiftedCenter
  fun_prop

private theorem gains_sq (c d : ℝ) (h : c^2+d^2=1) (b : ℝ) :
    (b*c)^2+(b*d)^2=b^2 := by
  linear_combination b^2*h

/-- Exact radial factorization in any signed, fixed unit gain direction,
including all amplitudes through zero. Both sides are actual generated
observation measures. -/
theorem radial_observation_eq_map (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1) (c d : ℝ)
    (h : c^2+d^2=1) :
    (pairObservationJoint μ x r (b*c) (b*d)).fst =
      (((linearObservationJoint μ x r b (gainScale b)).fst).prod (stdGaussian E)).map (frame c d h) := by
  have hPair : (b*c)^2+(b*d)^2 < 1 := (gains_sq c d h b).trans_lt hb
  have hs := gainScale_pos hb
  have hv := gainScale_sq hb
  have hvar : gainScale b ^ 2 + b^2 = 1 := by linarith
  rw [pairObservation_marginal μ x hr hPair, linearObservation_marginal μ x b hr hs hvar]
  let f := likelihoodRatio μ x r b (gainScale b)
  let γ := stdGaussian E
  change (γ.prod γ).withDensity _ = ((γ.withDensity f).prod γ).map (frame c d h)
  rw [prod_withDensity_left (measurable_ratio μ x r b (gainScale b))]
  change _ = ((γ.prod γ).withDensity (f ∘ Prod.fst)).map (frame c d h)
  rw [measurableEquiv_map_withDensity _ _ ((measurable_ratio μ x r b (gainScale b)).comp measurable_fst)]
  change (γ.prod γ).withDensity _ = ((γ.prod γ).map (rotate c d)).withDensity _
  rw [stdGaussian_prod_rotate c d h]
  congr 1
  funext z
  rw [pairLikelihoodRatio_formula]
  have hSc : noiseScale (b*c) (b*d) = gainScale b := by
    unfold noiseScale gainNorm gainScale
    rw [Real.sq_sqrt (by positivity), gains_sq c d h b]
  rw [hSc]
  unfold likelihoodRatio
  congr 3
  unfold shiftedCenter
  have he : (frame c d h).symm z = rotate c (-d) z := rfl
  rw [he]
  congr 1
  change x+r • ((b*c) • z.1+(b*d) • z.2) = x+(r*b) • (c • z.1 - (-d) • z.2)
  simp only [smul_add, smul_smul, neg_smul, sub_neg_eq_add, mul_assoc]

/-- Weak two-row radial generator on tensor tests in the rotated frame.
The second row is a genuine independent ancillary Gaussian. The first
derivative is exactly the manuscript radial drift, with no approximation. -/
theorem radial_gain_weak_tensor {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1)
    (c d : ℝ) (h : c^2+d^2=1)
    (φ ψ : E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    :
    let μ := gibbs F
    let s := gainScale b
    let J := (linearObservationJoint μ x r b s).fst
    let e := frame (E := E) c d h
    HasDerivAt
      (fun u => ∫ z, φ (e.symm z).1 * ψ (e.symm z).2 ∂(pairObservationJoint μ x r (u*c) (u*d)).fst)
      ((∫ z, fderiv ℝ φ z (-r • meanForce μ F (r*s) (shiftedCenter x r b z)) ∂J) *
        (∫ z, ψ z ∂stdGaussian E)) b := by
  intro μ s J e
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hh := (scalar_gain_weak_velocity hF hL hZ x hr hb φ hφ hB hC).mul_const
    (∫ z, ψ z ∂stdGaussian E)
  apply hh.congr_of_eventuallyEq
  have hloc : ∀ᶠ u : ℝ in nhds b, u^2 < 1 :=
    (continuous_id.pow 2).continuousAt.eventually_lt continuousAt_const hb
  filter_upwards [hloc] with u hu
  rw [radial_observation_eq_map μ x hr hu c d h]
  let P := (linearObservationJoint μ x r u (gainScale u)).fst
  have : IsProbabilityMeasure (linearObservationJoint μ x r u (gainScale u)) :=
    scalarObservation_probability μ x hr u (gainScale u)

  change (∫ z, φ (e.symm z).1 * ψ (e.symm z).2 ∂Measure.map e (P.prod (stdGaussian E))) = _
  rw [integral_map_equiv e]
  simp only [MeasurableEquiv.symm_apply_apply]
  exact integral_prod_mul φ ψ


/-- Average a bounded C¹ test over the unused standard Gaussian coordinate,
retaining its exact continuous derivative and a uniform derivative bound. -/
private theorem smooth_first_row_test (c d : ℝ) (φ : E × E → ℝ)
    (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    let γ := stdGaussian E
    let K := (rotate c d).comp (ContinuousLinearMap.inl ℝ E E)
    let φbar := fun z => ∫ w, φ (rotate c d (z,w)) ∂γ
    let D := fun z => ∫ w, (fderiv ℝ φ (rotate c d (z,w))).comp K ∂γ
    (∀ z, HasFDerivAt φbar (D z) z) ∧ ContDiff ℝ 1 φbar ∧
      (∀ z, ‖φbar z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ φbar z‖ ≤ C * ‖K‖) := by
  intro γ K φbar D
  have hG := (contDiff_one_iff_fderiv.mp hφ).2
  let f := fun z w : E => φ (rotate c d (z,w))
  let f' := fun z w : E => (fderiv ℝ φ (rotate c d (z,w))).comp K
  have hfM (z : E) : Continuous (f z) := by unfold f; fun_prop
  have hfM' (z : E) : Continuous (f' z) :=
    (hG.comp (by fun_prop)).clm_comp continuous_const
  have hDom (z w : E) : ‖f' z w‖ ≤ C*‖K‖ :=
    ((fderiv ℝ φ (rotate c d (z,w))).opNorm_comp_le K).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hfD (z w : E) : HasFDerivAt (fun a => f a w) (f' z w) z := by
    change HasFDerivAt (φ ∘ rotate c d ∘ fun a => (a,w)) _ _
    have hR : HasFDerivAt (fun a : E => rotate c d (a,w)) K z :=
      (ContinuousLinearMap.hasFDerivAt (x := (z,w)) (rotate (E := E) c d)).comp z
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
    exact ((contDiff_one_iff_fderiv.mp hφ).1 (rotate c d (z,w))).hasFDerivAt.comp z hR
  have hfI (z : E) : Integrable (f z) γ := Integrable.of_bound
    (hfM z).stronglyMeasurable.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => hB _)
  have hDA (z : E) : HasFDerivAt φbar (D z) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := f) (F' := f') (μ := γ)
      (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun a => (hfM a).stronglyMeasurable.aestronglyMeasurable)
      (hfI z) (hfM' z).stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w a _ => hDom a w) (integrable_const _)
      (Filter.Eventually.of_forall fun w a _ => hfD a w)
  have hDC : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => C*‖K‖)
      (Filter.Eventually.of_forall fun a => (hfM' a).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall (hDom a))
      (integrable_const _) (Filter.Eventually.of_forall fun w =>
        ((hG.comp (by fun_prop : Continuous (fun a => rotate c d (a,w)))).clm_comp
           (continuous_const (y := K))).continuousAt)
  have hdEq : fderiv ℝ φbar = D := funext fun z => (hDA z).fderiv
  refine ⟨hDA, contDiff_one_iff_fderiv.mpr
    ⟨fun z => (hDA z).differentiableAt, hdEq ▸ hDC⟩, ?_, ?_⟩
  · intro z
    have hv := norm_integral_le_of_norm_le (μ := γ) (integrable_const B)
      (Filter.Eventually.of_forall fun w : E => hB (rotate c d (z,w)))
    simpa only [integral_const, probReal_univ, one_smul] using hv
  · intro z
    rw [hdEq]
    have hv := norm_integral_le_of_norm_le (μ := γ) (integrable_const (C*‖K‖))
      (Filter.Eventually.of_forall (hDom z))
    simpa only [integral_const, probReal_univ, one_smul] using hv

/-- Eq. (transport)'s weak two-row velocity for any fixed unit gain direction
(c,d), signed amplitude b, and any bounded C¹ test with bounded derivative.
The displayed nested integral is exactly integration in the rotated frame
of the true pair law; the velocity is the rotated vector (-r Q,0). -/
theorem radial_gain_weak_velocity {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1)
    (c d : ℝ) (h : c^2+d^2=1)
    (φ : E × E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    let μ := gibbs F
    let s := gainScale b
    let J := (linearObservationJoint μ x r b s).fst
    let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r b z)
    HasDerivAt
      (fun u => ∫ z, φ z ∂(pairObservationJoint μ x r (u*c) (u*d)).fst)
      (∫ z, ∫ w, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (-r • Q z,0)) ∂stdGaussian E ∂J) b := by
  intro μ s J Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  let γ := stdGaussian E
  let K := (rotate c d).comp (ContinuousLinearMap.inl ℝ E E)
  let φbar := fun z => ∫ w, φ (rotate c d (z,w)) ∂γ
  let D := fun z => ∫ w, (fderiv ℝ φ (rotate c d (z,w))).comp K ∂γ
  obtain ⟨hD, hφbar, hB', hC'⟩ := smooth_first_row_test c d φ hφ hB hC
  have hh := scalar_gain_weak_velocity hF hL hZ x hr hb φbar hφbar hB' hC'
  have hstep : (∫ z, fderiv ℝ φbar z (-r • Q z) ∂J) =
      ∫ z, ∫ w, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (-r • Q z,0)) ∂γ ∂J := by
    apply integral_congr_ae
    filter_upwards with z
    rw [(hD z).fderiv]
    have hm : Continuous (fun w => (fderiv ℝ φ (rotate c d (z,w))).comp K) :=
      ((contDiff_one_iff_fderiv.mp hφ).2.comp (by fun_prop)).clm_comp continuous_const
    have hi : Integrable (fun w => (fderiv ℝ φ (rotate c d (z,w))).comp K) γ :=
      Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (C*‖K‖)
        (Filter.Eventually.of_forall fun w =>
          ((fderiv ℝ φ (rotate c d (z,w))).opNorm_comp_le K).trans
            (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    change (ContinuousLinearMap.apply ℝ ℝ (-r • Q z)) (∫ w,
      (fderiv ℝ φ (rotate c d (z,w))).comp K ∂γ) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (-r • Q z)).integral_comp_comm hi]
    rfl
  change HasDerivAt _ _ _ at hh
  rw [hstep] at hh
  apply hh.congr_of_eventuallyEq
  have hloc : ∀ᶠ u : ℝ in nhds b, u^2 < 1 :=
    (continuous_id.pow 2).continuousAt.eventually_lt continuousAt_const hb
  filter_upwards [hloc] with u hu
  rw [radial_observation_eq_map μ x hr hu c d h, integral_map_equiv]
  let P := (linearObservationJoint μ x r u (gainScale u)).fst
  have : IsProbabilityMeasure (linearObservationJoint μ x r u (gainScale u)) :=
    scalarObservation_probability μ x hr u (gainScale u)
  have hi : Integrable (fun p : E × E => φ (rotate c d p)) (P.prod γ) :=
    Integrable.of_bound (hφ.continuous.comp (rotate c d).continuous).stronglyMeasurable.aestronglyMeasurable
      B (Filter.Eventually.of_forall fun p => hB (rotate c d p))
  change (∫ p, φ (rotate c d p) ∂P.prod γ) = _
  rw [integral_prod _ hi]

end
end ColdStartV13.RadialGainVelocity
