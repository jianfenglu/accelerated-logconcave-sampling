import ColdStartV13.VisitGaussianProjectionMoments

/-! Section 6.2: one integrated coordinate preserves a polynomial
density derivative ratio. The bound uses the true marginal density in
the denominator, not an assumed uniformly Gaussian conditional fibre. -/
namespace ColdStartV13.VisitGaussianProjectionRatio

open MeasureTheory Filter Set
open ColdStartV13.VisitGaussianProjectionMoments
open ColdStartV13.ConditionalDensity ColdStartV13.GaussianFiberTails

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem prefix_jet_with_polynomial_ratio
    (p : H × ℝ → ℝ) (k : ℕ) {C L c b D : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hc : 0 < c) (hb : 0 < b) (hD : 0 ≤ D)
    (hp : ContDiff ℝ 1 p)
    (hup : ∀ z, p z ≤ C*Real.exp (-c*‖z‖^2))
    (hlo : ∀ z, L*Real.exp (-b*‖z‖^2) ≤ p z)
    (hRat : ∀ z, ‖fderiv ℝ p z‖ ≤ D*(1+‖z‖)^k*p z) :
    GaussianJetBound (prefixMass p) ∧
    (∃ L' > 0, ∀ x, L'*Real.exp (-b*‖x‖^2) ≤ prefixMass p x) ∧
    ∃ K > 0, ∀ x, ‖fderiv ℝ (prefixMass p) x‖ ≤ K*(1+‖x‖)^k*prefixMass p x := by
  have hpos (z : H × ℝ) : 0 < p z := lt_of_lt_of_le (by positivity) (hlo z)
  obtain ⟨B,hB,habs⟩ := SourceGaussianTails.polynomial_absorbed_in_gaussian hc k
  let A := C+D*C*B
  have hA : 0 < A := by dsimp [A]; positivity
  have hJet (z : H × ℝ) :
      max ‖p z‖ ‖fderiv ℝ p z‖ ≤ A*Real.exp (-(c/2)*‖z‖^2) := by
    apply max_le
    · rw [Real.norm_of_nonneg (hpos z).le]
      refine (hup z).trans ?_
      apply mul_le_mul _ _ (Real.exp_nonneg _) hA.le
      · exact le_add_of_nonneg_right (by positivity : 0 ≤ D*C*B)
      · exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le (sq_nonneg ‖z‖)])
    · calc
        ‖fderiv ℝ p z‖ ≤ D*(1+‖z‖)^k*p z := hRat z
        _ ≤ (D*C)*((1+‖z‖)^k*Real.exp (-c*‖z‖^2)) := by
          simpa only [mul_assoc,mul_left_comm,mul_comm] using
            mul_le_mul_of_nonneg_left (hup z) (by positivity : 0 ≤ D*(1+‖z‖)^k)
        _ ≤ (D*C)*(B*Real.exp (-(c/2)*‖z‖^2)) :=
          mul_le_mul_of_nonneg_left (habs _ (norm_nonneg _)) (by positivity)
        _ ≤ A*Real.exp (-(c/2)*‖z‖^2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _)
  have hGauss : GaussianJetBound p := ⟨hp,hpos,A,c/2,hA,by positivity,hJet⟩
  refine ⟨(gaussian_prefix_and_cdf hGauss).1, ?_⟩
  have hAbsY (x : H) (y : ℝ) : y^2 ≤ ‖(x,y)‖^2 := by
    have h : ‖y‖ ≤ ‖(x,y)‖ := le_max_right _ _
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg y) h 2
  have hOne (x : H) (y : ℝ) : p (x,y) ≤ C*Real.exp (-c*y^2) :=
    (hup (x,y)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [
        mul_le_mul_of_nonneg_left (hAbsY x y) hc.le])) hC.le)
  have hP (x : H) : Integrable (fun y : ℝ => p (x,y)) volume :=
    ((integrable_exp_neg_mul_sq hc).const_mul C).mono'
      (hp.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hpos (x,y)).le]; exact hOne x y)
  have hIntLo : Integrable (fun y : ℝ => Real.exp (-b*‖y‖^2)) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using integrable_exp_neg_mul_sq hb
  have hPosLo : 0 < ∫ y : ℝ, Real.exp (-b*‖y‖^2) ∂volume := integral_exp_pos hIntLo
  obtain ⟨L',hL',hML⟩ := marginal_lower_of_joint volume p hL hb.le hP hlo hIntLo hPosLo
  refine ⟨⟨L',hL',hML⟩, ?_⟩
  have hIG : Integrable (fun y : ℝ => Real.exp (-(c/4)*‖y‖^2)) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      integrable_exp_neg_mul_sq (show 0 < c/4 by positivity)
  obtain ⟨K,hK,hMom⟩ := retained_polynomial_moment volume k hC hL' hc hb.le hIG
  let I : H →L[ℝ] H × ℝ := ContinuousLinearMap.inl ℝ H ℝ
  let J := fun (x : H) (y : ℝ) => (fderiv ℝ p (x,y)).comp I
  have hCnt := hp.continuous_fderiv (by norm_num)
  have hJC (x : H) : Continuous (J x) :=
    (hCnt.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hDer (x : H) (y : ℝ) : HasFDerivAt (fun z => p (z,y)) (J x y) x := by
    have hh : HasFDerivAt (fun z : H => (z,y)) I x := by
      simpa [I] using (I.hasFDerivAt (x:=x)).add_const ((0:H),y)
    exact (hp.differentiable_one (x,y)).hasFDerivAt.comp x hh
  have hNorm (x : H) (y : ℝ) :
      ‖J x y‖ ≤ ‖I‖*A*Real.exp (-(c/4)*‖y‖^2) := by
    have h1 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hJet (x,y))) (norm_nonneg I)
    have h2 : Real.exp (-(c/2)*‖(x,y)‖^2) ≤ Real.exp (-(c/4)*‖y‖^2) := by
      apply Real.exp_le_exp.mpr
      rw [Real.norm_eq_abs,sq_abs]
      exact (mul_le_mul_of_nonpos_left (hAbsY x y) (show -(c/2) ≤ 0 by linarith)).trans
        (mul_le_mul_of_nonneg_right (show -(c/2) ≤ -(c/4) by linarith) (sq_nonneg y))
    calc
      ‖J x y‖ ≤ ‖fderiv ℝ p (x,y)‖*‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (A*Real.exp (-(c/2)*‖(x,y)‖^2))*‖I‖ := h1
      _ ≤ (A*Real.exp (-(c/4)*‖y‖^2))*‖I‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA.le) (norm_nonneg I)
      _ = _ := by ring
  have hJI (x : H) : Integrable (J x) volume :=
    (hIG.const_mul (‖I‖*A)).mono' (hJC x).aestronglyMeasurable
      (Eventually.of_forall fun y => hNorm x y)
  have hF (x : H) : HasFDerivAt (prefixMass p) (∫ y, J x y ∂volume) x :=
    (hasFDerivAt_integral_of_dominated_of_fderiv_le (x₀:=x) (s:=univ) univ_mem
      (Eventually.of_forall fun z => (hP z).aestronglyMeasurable) (hP x)
      (hJC x).aestronglyMeasurable
      (Eventually.of_forall fun y z _ => hNorm z y) (hIG.const_mul (‖I‖*A))
      (Eventually.of_forall fun y z _ => hDer z y))
  let D' := ‖I‖*D+1
  have hD' : 0 < D' := by dsimp [D']; positivity
  refine ⟨D'*K, mul_pos hD' hK, ?_⟩
  intro x
  let f := fun y : ℝ => ‖J x y‖/(D'*p (x,y))
  have hf : Continuous f := (hJC x).norm.div
      ((hp.continuous.comp (continuous_const.prodMk continuous_id)).const_mul D')
      (fun y => (mul_pos hD' (hpos (x,y))).ne')
  have hfn (y : ℝ) : 0 ≤ f y := div_nonneg (norm_nonneg _) (mul_nonneg hD'.le (hpos _).le)
  have hfp (y : ℝ) : f y ≤ (1+‖x‖+‖y‖)^k := by
    apply (div_le_iff₀ (mul_pos hD' (hpos (x,y)))).2
    have h₁ : ‖(x,y)‖ ≤ ‖x‖+‖y‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 1+‖(x,y)‖ by positivity)
      (show 1+‖(x,y)‖ ≤ 1+‖x‖+‖y‖ by linarith only [h₁]) k
    have h₃ : ‖J x y‖ ≤ (‖I‖*D)*(1+‖(x,y)‖)^k*p (x,y) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa only [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_right (hRat (x,y)) (norm_nonneg I)
    refine h₃.trans ?_
    have h₄ : ‖I‖*D ≤ D' := le_add_of_nonneg_right zero_le_one
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right (mul_le_mul h₄ h₂ (by positivity) hD'.le) (hpos (x,y)).le
  obtain ⟨_, hMp⟩ := hMom ‖x‖ (fun y => p (x,y)) f (norm_nonneg _) (hP x)
    (fun y => (hpos (x,y)).le)
    (fun y => by simpa only [Real.norm_eq_abs,sq_abs] using hOne x y)
    (hML x) hf.aestronglyMeasurable hfn hfp
  have hPx : 0 < prefixMass p x := lt_of_lt_of_le (by positivity) (hML x)
  have hh := (div_le_iff₀ hPx).1 hMp
  have hEq (y : ℝ) : ‖J x y‖ = D'*(f y*p (x,y)) := by
    dsimp [f]
    field_simp [(mul_pos hD' (hpos (x,y))).ne', hD'.ne', (hpos (x,y)).ne']
  rw [(hF x).fderiv]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [hEq]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh hD'.le).trans_eq (by ring)

#print axioms prefix_jet_with_polynomial_ratio
end
end ColdStartV13.VisitGaussianProjectionRatio
