import ColdStartV13.GainFlow
import ColdStartV13.ObservationDerivatives

/-!
# Joint operator-norm continuity of Gaussian posterior covariances

Gaussian damping controls continuous quadratic-growth marks without prior
moments. The smoothed Hessian is the difference of the inverse-variance
Riesz map and the scaled actual posterior covariance.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianPosterior
open ColdStartV13.ForceContinuity
open scoped NNReal ENNReal Topology

namespace ColdStartV13.PosteriorHessianContinuity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_le_one (r : ℝ) (y a : E) : weight r y a ≤ 1 := by
  unfold weight
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sq_distance_mul_weight_le {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (y a : E) :
    ‖a-y‖^2 * weight r y a ≤ 2*R^2 := by
  let u := ‖a-y‖^2/(2*r^2)
  have h₁ := Real.mul_exp_neg_le_exp_neg_one u
  have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hi := mul_le_mul_of_nonneg_left (h₁.trans h₂) (show 0 ≤ 2*r^2 by positivity)
  unfold weight
  have he : 2*r^2*u = ‖a-y‖^2 := by unfold u; field_simp
  rw [neg_div]
  change ‖a-y‖^2 * Real.exp (-u) ≤ _
  rw [← he, mul_assoc]
  exact hi.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R+r by linarith)])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem normalizer_positive (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (y : E) :
    0 < normalizer μ r y := by
  have h : Continuous (weight r y) := by unfold weight; fun_prop
  have hi : Integrable (weight r y) μ := Integrable.of_bound h.stronglyMeasurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight _ _ _ from Real.exp_nonneg _)]
      exact weight_le_one r y a)
  exact integral_exp_pos hi


section Marks

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Posterior expectations of continuous quadratic-growth marks vary
continuously with positive radius and center, with no prior moment premise. -/
theorem posterior_quadratic_mark_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → V) (hf : Continuous f) (B : ℝ) (hB₀ : 0 ≤ B)
    (hb : ∀ a, ‖f a‖ ≤ B*(1+‖a‖^2)) (p : ℝ×E) (hr : 0 < p.1) :
    ContinuousAt (fun w : ℝ×E => ∫ a, f a ∂posterior μ w.1 w.2) p := by
  let W := fun w : ℝ×E => fun a : E => weight w.1 w.2 a
  let n := fun w => ∫ a, W w a ∂μ
  let N := fun w => ∫ a, W w a • f a ∂μ
  have hW (w : ℝ×E) : Continuous (W w) := by unfold W weight; fun_prop
  have hWa (a : E) : ContinuousAt (fun w : ℝ×E => W w a) p := by
    unfold W weight
    have hden : 2*p.1^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne')
    have hcD : Continuous (fun w : ℝ×E => 2*w.1^2) := by fun_prop
    have hcN : Continuous (fun w : ℝ×E => -‖a-w.2‖^2) := by fun_prop
    exact Real.continuous_exp.continuousAt.comp (hcN.continuousAt.div hcD.continuousAt hden)
  have hn : ContinuousAt n p :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Filter.Eventually.of_forall fun w => (hW w).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => Filter.Eventually.of_forall fun a => by
        change ‖weight w.1 w.2 a‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight _ _ _ from Real.exp_nonneg _)]
        exact weight_le_one w.1 w.2 a)
      (integrable_const _) (Filter.Eventually.of_forall hWa)
  let R : ℝ := p.1+1
  let Y : ℝ := ‖p.2‖+1
  let C : ℝ := B*(1+4*R^2+2*Y^2)
  have hloc : ∀ᶠ w : ℝ×E in nhds p, 0 < w.1 ∧ w.1 < R ∧ ‖w.2‖ < Y :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hr).and
      ((continuous_fst.continuousAt.eventually_lt continuousAt_const (by dsimp [R]; linarith)).and
       ((continuous_snd.norm).continuousAt.eventually_lt continuousAt_const (by dsimp [Y]; linarith)))
  have hB : ∀ᶠ w : ℝ×E in nhds p, ∀ᵐ a ∂μ, ‖W w a • f a‖ ≤ C := by
    filter_upwards [hloc] with w hw
    filter_upwards with a
    let U := weight w.1 w.2 a
    have h0 : 0 ≤ U := Real.exp_nonneg _
    have h1 : U ≤ 1 := weight_le_one w.1 w.2 a
    have ha : ‖a‖ ≤ ‖a-w.2‖+‖w.2‖ := norm_le_norm_sub_add a w.2
    have hs : ‖a‖^2 ≤ 2*‖a-w.2‖^2+2*‖w.2‖^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ ‖a-w.2‖+‖w.2‖+‖a‖ by positivity)
      nlinarith [sq_nonneg (‖a-w.2‖-‖w.2‖)]
    have hh : ‖w.2‖^2 ≤ Y^2 := by
      have hm := mul_nonneg (sub_nonneg.mpr hw.2.2.le) (show 0 ≤ Y+‖w.2‖ by dsimp [Y]; positivity)
      nlinarith
    have h2 : ‖a-w.2‖^2*U ≤ 2*R^2 := sq_distance_mul_weight_le hw.1 hw.2.1.le w.2 a
    have h3 : ‖w.2‖^2*U ≤ Y^2 :=
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (by simpa using hh)
    change ‖U • f a‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg h0]
    have h4 := mul_le_mul_of_nonneg_left (hb a) h0
    have h5 := mul_le_mul_of_nonneg_right hs h0
    apply h4.trans
    dsimp [C]
    have hU : U*(1+‖a‖^2) ≤ 1+4*R^2+2*Y^2 := by nlinarith
    calc
      _ = B*(U*(1+‖a‖^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU hB₀
  have hN : ContinuousAt N p :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall fun w =>
        ((hW w).smul hf).stronglyMeasurable.aestronglyMeasurable)
      hB (integrable_const _)
      (Filter.Eventually.of_forall fun a => (hWa a).smul continuousAt_const)
  have hnPos : 0 < n p := normalizer_positive μ p.1 p.2
  have hEq (w : ℝ×E) : (∫ a, f a ∂posterior μ w.1 w.2) = (n w)⁻¹ • N w := by
    rw [posterior, integral_tilted]
    unfold n N W
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with a
    unfold weight
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [show (fun w : ℝ×E => ∫ a, f a ∂posterior μ w.1 w.2) = n⁻¹ • N from funext hEq]
  exact (hn.inv₀ hnPos.ne').smul hN


end Marks

section Hessian

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [MeasurableSpace E] [BorelSpace E] in
private def rankSquare (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((toDual ℝ E) z).smulRight ((toDual ℝ E) z)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_rankSquare : Continuous (rankSquare (E:=E)) := by
  change Continuous (fun z : E =>
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) ((toDual ℝ E) z) ((toDual ℝ E) z))
  exact ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous.comp
    (toDual ℝ E).continuous).clm_apply (toDual ℝ E).continuous

omit [MeasurableSpace E] [BorelSpace E] in
private theorem rankSquare_norm (z : E) : ‖rankSquare z‖ = ‖z‖^2 := by
  rw [rankSquare,ContinuousLinearMap.norm_smulRight_apply,(toDual ℝ E).norm_map,pow_two]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem rankSquare_apply (z v w : E) :
    rankSquare z v w = inner ℝ v z * inner ℝ w z := by
  change (inner ℝ z v)*inner ℝ z w = _
  rw [real_inner_comm z v,real_inner_comm z w]

/-- Joint radius-center continuity of the actual posterior covariance in
continuous bilinear-map operator norm. -/
theorem posterior_covariance_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    (p : ℝ×E) (hr : 0 < p.1) :
    ContinuousAt (fun w : ℝ×E => covarianceBilin (posterior μ w.1 w.2)) p := by
  let P := fun w : ℝ×E => posterior μ w.1 w.2
  have hmean : ContinuousAt (fun w : ℝ×E => ∫ z, z ∂P w) p :=
    posterior_mark_continuousAt μ id LipschitzWith.id p hr
  have hN : ContinuousAt (fun w : ℝ×E => ∫ z, rankSquare z ∂P w) p :=
    posterior_quadratic_mark_continuousAt μ rankSquare continuous_rankSquare 1 zero_le_one
      (fun z => by rw [rankSquare_norm,one_mul]; linarith) p hr
  have hrank := continuous_rankSquare.continuousAt.comp hmean
  have hform (q : ℝ×E) (hq : 0 < q.1) :
      covarianceBilin (P q) = (∫ z, rankSquare z ∂P q)-rankSquare (∫ z, z ∂P q) := by
    have hP := ColdStartV13.PosteriorMoments.position_memLp μ hq q.2
    let : IsProbabilityMeasure (P q) := hP.1
    have hz : Integrable (id : E → E) (P q) := hP.2.integrable (by norm_num)
    have hA : Integrable (rankSquare (E:=E)) (P q) := by
      have hh : Integrable (fun z : E => ‖z‖^2) (P q) := hP.2.integrable_norm_pow'
      refine hh.mono continuous_rankSquare.stronglyMeasurable.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun z => by rw [rankSquare_norm,Real.norm_of_nonneg (sq_nonneg _)]
    ext v w
    let L := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E→L[ℝ]ℝ) v)
    have hL := L.integral_comp_comm hA
    have hQ (A : E→L[ℝ]E→L[ℝ]ℝ) : L A = A v w := rfl
    simp only [hQ,rankSquare_apply] at hL
    have hv : MemLp (fun z => inner ℝ v z) 2 (P q) := (innerSL ℝ v).comp_memLp' hP.2
    have hw : MemLp (fun z => inner ℝ w z) 2 (P q) := (innerSL ℝ w).comp_memLp' hP.2
    have hm (v : E) : (∫ z, inner ℝ v z ∂P q) = inner ℝ v (∫ z, z ∂P q) :=
      (innerSL ℝ v).integral_comp_comm hz
    rw [covarianceBilin_apply_eq_cov hP.2,covariance_eq_sub hv hw]
    simp only [Pi.mul_apply, sub_apply,rankSquare_apply,hm,hL]
  apply (hN.sub hrank).congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hr] with q hq
  exact (hform q hq).symm

/-- Actual normalized smoothed Hessian, jointly continuous at all positive
radii. The norm is the norm on twice-curried continuous linear maps. -/
theorem smoothed_hessian_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    (p : ℝ×E) (hr : 0 < p.1) :
    ContinuousAt (fun w : ℝ×E => fderiv ℝ (fderiv ℝ (smoothedPotential μ w.1)) w.2) p := by
  let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let C := fun w : ℝ×E => covarianceBilin (posterior μ w.1 w.2)
  let H := fun w : ℝ×E => (w.1^2)⁻¹ • I - (w.1^4)⁻¹ • C w
  have hR (n : ℕ) : ContinuousAt (fun w : ℝ×E => (w.1^n)⁻¹) p :=
    (continuous_fst.pow n).continuousAt.inv₀ (pow_ne_zero _ hr.ne')
  have hC : ContinuousAt C p := posterior_covariance_continuousAt μ p hr
  have hH : ContinuousAt H p :=
    ((hR 2).smul continuousAt_const).sub ((hR 4).smul hC)
  apply hH.congr
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hr] with q hq
  ext v w
  change (q.1^2)⁻¹ * inner ℝ v w - (q.1^4)⁻¹ * C q v w =
    fderiv ℝ (fderiv ℝ (smoothedPotential μ q.1)) q.2 v w
  exact (posterior_hessian_eq μ hq q.2 v w).symm

end Hessian

section Gain

open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFieldLipschitz
open ColdStartV13.ObservationDerivatives ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Explicit derivative of the actual gain field with respect to the
observed pair. -/
def fieldJacobian (μ : Measure E) (x : E) (r : ℝ) (g v : Gain) (z : E×E) :
    E×E →L[ℝ] E×E :=
  let A := centerLinear (E:=E) r g
  let D := velocityLinear (E:=E) r v
  let H := fderiv ℝ (fderiv ℝ (smoothedPotential μ (r*radius g))) (x+A z)
  D.comp (((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp H).comp A)

/-- The actual field is spatially Fréchet differentiable, with the genuine
posterior Hessian rather than a separately assumed operator. -/
theorem gainField_hasFDerivAt_space {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r) (G : ℝ → Gain) (t : ℝ) (hg : G t ∈ disk) (z : E×E) :
    HasFDerivAt (actualVelocity (gibbs F) F r x G t)
      (fieldJacobian (gibbs F) x r (G t) (deriv G t) z) z := by
  let g := G t
  let v := deriv G t
  let A := centerLinear (E:=E) r g
  let D := velocityLinear (E:=E) r v
  have hs : 0 < r*radius g := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hA (u : E×E) : x + A u = x+r • (g.1 • u.1+g.2 • u.2) := by
    simp [A,centerLinear,smul_add,smul_smul]
  have hC := (A.hasFDerivAt (x:=z)).const_add x
  have hQ := meanForce_hasFDerivAt hF hL hZ hs (x+A z)
  have hv := D.hasFDerivAt.comp z (hQ.comp z hC)
  apply hv.congr_of_eventuallyEq
  filter_upwards with u
  change actualVelocity (gibbs F) F r x G t u =
    D (meanForce (gibbs F) F (r*radius g) (x+A u))
  rw [hA]
  simp [actualVelocity,pairForce,D,velocityLinear,g,v,smul_smul,mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_centerLinear (r : ℝ) : Continuous (centerLinear (E:=E) r) := by
  unfold centerLinear
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_velocityLinear (r : ℝ) : Continuous (velocityLinear (E:=E) r) := by
  have h₁ : Continuous (fun v : Gain =>
      (-r*v.1) • ContinuousLinearMap.id ℝ E) := by fun_prop
  have h₂ : Continuous (fun v : Gain =>
      (-r*v.2) • ContinuousLinearMap.id ℝ E) := by fun_prop
  let P := ContinuousLinearMap.prodL (𝕜:=ℝ) (E:=E) (F:=E) (G:=E) ℝ
  exact P.continuous.comp (h₁.prodMk h₂)

/-- Joint continuity of the explicit spatial Jacobian when both the gain
and the center move, and with arbitrary gain velocity. -/
theorem fieldJacobian_continuousAt (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) (p : Gain×Gain×(E×E)) (hg : p.1 ∈ disk) :
    ContinuousAt (fun q : Gain×Gain×(E×E) => fieldJacobian μ x r q.1 q.2.1 q.2.2) p := by
  let A := fun q : Gain×Gain×(E×E) => centerLinear (E:=E) r q.1
  let D := fun q : Gain×Gain×(E×E) => velocityLinear (E:=E) r q.2.1
  let c := fun q : Gain×Gain×(E×E) => (r*radius q.1,x+A q q.2.2)
  have hA : Continuous A := (continuous_centerLinear r).comp continuous_fst
  have hD : Continuous D := (continuous_velocityLinear r).comp (continuous_fst.comp continuous_snd)
  have hc₁ : Continuous (fun q : Gain×Gain×(E×E) => r*radius q.1) := by unfold radius; fun_prop
  have hc₂ : Continuous (fun q : Gain×Gain×(E×E) => x+A q q.2.2) :=
    continuous_const.add (hA.clm_apply (continuous_snd.comp continuous_snd))
  have hc : Continuous c := hc₁.prodMk hc₂
  have hs : 0 < (c p).1 := mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr hg))
  have hh := (smoothed_hessian_continuousAt μ (c p) hs).comp hc.continuousAt
  let J := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hj : ContinuousAt (fun q : Gain×Gain×(E×E) =>
      J.comp (fderiv ℝ (fderiv ℝ (smoothedPotential μ (c q).1)) (c q).2)) p :=
    continuousAt_const.clm_comp hh
  exact hD.continuousAt.clm_comp (hj.clm_comp hA.continuousAt)

/-- The genuine derivative in the space variables is jointly continuous
along a C¹ gain path in time and observation. -/
theorem gainField_space_derivative_continuousAt {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r) (G : ℝ → Gain) (hG : ContDiff ℝ 1 G)
    (p : ℝ×(E×E)) (hg : G p.1 ∈ disk) :
    ContinuousAt (fun q : ℝ×(E×E) =>
      fderiv ℝ (actualVelocity (gibbs F) F r x G q.1) q.2) p := by
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let c := fun q : ℝ×(E×E) => (G q.1,deriv G q.1,q.2)
  have hD : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  have hc : Continuous c :=
    (hG.continuous.comp continuous_fst).prodMk ((hD.comp continuous_fst).prodMk continuous_snd)
  have hj := (fieldJacobian_continuousAt μ x hr (c p) hg).comp hc.continuousAt
  apply hj.congr
  have hOp : ∀ᶠ q : ℝ×(E×E) in 𝓝 p, G q.1 ∈ disk :=
    (hG.continuous.comp continuous_fst).continuousAt (disk_open.mem_nhds hg)
  filter_upwards [hOp] with q hq
  exact (gainField_hasFDerivAt_space hF hL hZ x hr G q.1 hq q.2).fderiv.symm

end Gain

end
end ColdStartV13.PosteriorHessianContinuity
