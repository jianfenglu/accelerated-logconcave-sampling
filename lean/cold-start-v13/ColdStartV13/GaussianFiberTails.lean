import ColdStartV13.ConditionalCDFRegularity

/-! # Gaussian first-jet envelopes survive a scalar marginal

Together with the actual conditional CDF theorem, this provides the same
regularity hypotheses at every recursive prefix of a tame joint density. -/
namespace ColdStartV13.GaussianFiberTails

open MeasureTheory Filter Set
open ColdStartV13.ConditionalDensity ColdStartV13.ConditionalCDFRegularity
open scoped Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def GaussianJetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) : Prop :=
  ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x, max ‖p x‖ ‖fderiv ℝ p x‖ ≤ C*Real.exp (-c*‖x‖^2)

omit [NormedSpace ℝ H] in
theorem split_norm_energy (x : H × ℝ) :
    (‖x.1‖^2+x.2^2)/2 ≤ ‖x‖^2 := by
  have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have hs1 := pow_le_pow_left₀ (norm_nonneg x.1) h1 2
  have hs2 := pow_le_pow_left₀ (norm_nonneg x.2) h2 2
  rw [Real.norm_eq_abs,sq_abs] at hs2
  linarith only [hs1,hs2]

theorem split_gaussian_bound {p : H × ℝ → ℝ} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hB : ∀ x, max ‖p x‖ ‖fderiv ℝ p x‖ ≤ C*Real.exp (-c*‖x‖^2))
    (x : H) (y : ℝ) :
    max ‖p (x,y)‖ ‖fderiv ℝ p (x,y)‖ ≤
      (C*Real.exp (-(c/2)*‖x‖^2))*Real.exp (-(c/2)*y^2) := by
  refine (hB (x,y)).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (split_norm_energy (x,y)) hc.le
  linarith only [h]

theorem gaussian_prefix_and_cdf {p : H × ℝ → ℝ} (h : GaussianJetBound p) :
    GaussianJetBound (prefixMass p) ∧ ContDiff ℝ 1 (ColdStartV13.ParametricQuantile.cum
      (conditionalDensity p)) := by
  obtain ⟨hp,hpos,C,c,hC,hc,hB⟩ := h
  let β := c/2
  let f := fun y : ℝ => Real.exp (-β*y^2)
  have hβ : 0 < β := by unfold β; positivity
  have hiF : Integrable f volume := integrable_exp_neg_mul_sq hβ
  let A := ∫ y, f y ∂volume
  have hA : 0 < A := integral_exp_pos (integrable_exp_neg_mul_sq hβ)
  let I : H →L[ℝ] H × ℝ := ContinuousLinearMap.inl ℝ H ℝ
  let D := fun x : H => fun y : ℝ => (fderiv ℝ p (x,y)).comp I
  have hExp (x : H) : Real.exp (-β*‖x‖^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sq_nonneg _))
  have hpB (x : H) (y : ℝ) : ‖p (x,y)‖ ≤ (C*Real.exp (-β*‖x‖^2))*f y :=
    (le_max_left _ _).trans (split_gaussian_bound hC hc hB x y)
  have hDB (x : H) (y : ℝ) : ‖D x y‖ ≤ (‖I‖*(C*Real.exp (-β*‖x‖^2)))*f y := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (split_gaussian_bound hC hc hB x y)) (norm_nonneg I)
    change ‖fderiv ℝ p (x,y)‖*‖I‖ ≤ (C*Real.exp (-β*‖x‖^2))*f y*‖I‖ at hh
    convert hh using 1
    ring
  have hP (x : H) : Integrable (fun y => p (x,y)) volume :=
    (hiF.const_mul _).mono' (hp.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable (Eventually.of_forall (hpB x))
  have hCnt := hp.continuous_fderiv (by norm_num)
  have hmD (x : H) : AEStronglyMeasurable (D x) (volume : Measure ℝ) :=
    ((hCnt.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const).aestronglyMeasurable
  have hDer (x : H) (y : ℝ) : HasFDerivAt (fun z => p (z,y)) (D x y) x :=
    by
      have hh : HasFDerivAt (fun z : H => (z,y)) I x := by
        simpa [I] using (I.hasFDerivAt (x:=x)).add_const ((0:H),y)
      exact (hp.differentiable_one (x,y)).hasFDerivAt.comp x hh
  have hDom : ∀ᵐ y ∂(volume : Measure ℝ), ∀ x : H, ‖D x y‖ ≤ (‖I‖*C)*f y := by
    filter_upwards with y x
    refine (hDB x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC.le (hExp x)) (norm_nonneg I)
  have hMD : ContDiff ℝ 1 (prefixMass p) := by
    apply contDiff_one_integral hP hmD hDer
    · intro y
      exact (hCnt.comp (continuous_id.prodMk continuous_const)).clm_comp continuous_const
    · intro x
      exact ⟨univ,univ_mem,_,hiF.const_mul _,hDom.mono fun y hy z _ => hy z⟩
  refine ⟨⟨hMD,prefixMass_pos (fun x => hp.continuous.comp (continuous_const.prodMk continuous_id)) hP hpos,
      (‖I‖+1)*C*A,β,by positivity,hβ,?_⟩,?_⟩
  · intro x
    have hfD := hasFDerivAt_integral_of_dominated_of_fderiv_le (x₀:=x) (s:=univ) univ_mem
      (Eventually.of_forall fun z => (hP z).aestronglyMeasurable) (hP x) (hmD x)
      (hDom.mono fun y hy z _ => hy z) (hiF.const_mul (‖I‖*C))
      (Eventually.of_forall fun y z _ => hDer z y)
    change HasFDerivAt (prefixMass p) (∫ y, D x y ∂volume) x at hfD
    apply max_le
    · unfold prefixMass
      refine (norm_integral_le_integral_norm _).trans ?_
      have h := integral_mono_ae (hP x).norm (hiF.const_mul _) (Eventually.of_forall (hpB x))
      rw [integral_const_mul] at h
      change _ ≤ (C*Real.exp (-β*‖x‖^2))*A at h
      refine h.trans ?_
      have h0 := mul_nonneg (mul_nonneg (norm_nonneg I) hC.le)
        (mul_nonneg hA.le (Real.exp_pos (-β*‖x‖^2)).le)
      nlinarith only [h0]
    · rw [hfD.fderiv]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hiD : Integrable (D x) volume :=
        (hiF.const_mul _).mono' (hmD x) (Eventually.of_forall (hDB x))
      have h := integral_mono_ae hiD.norm (hiF.const_mul _) (Eventually.of_forall (hDB x))
      rw [integral_const_mul] at h
      change _ ≤ (‖I‖*(C*Real.exp (-β*‖x‖^2)))*A at h
      refine h.trans ?_
      have h0 := mul_nonneg hC.le (mul_nonneg hA.le (Real.exp_pos (-β*‖x‖^2)).le)
      nlinarith only [h0]
  · apply conditional_cdf_contDiff_of_gaussian_derivative hp hP hpos hC.le hβ
    rintro ⟨x,y⟩
    refine ((le_max_right _ _).trans (split_gaussian_bound hC hc hB x y)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (hExp x)) (Real.exp_pos _).le

end
end ColdStartV13.GaussianFiberTails
