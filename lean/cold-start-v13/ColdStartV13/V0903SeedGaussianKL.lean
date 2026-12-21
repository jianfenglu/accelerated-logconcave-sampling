import ColdStartV13.GibbsLikelihoodLogSobolev
import ColdStartV13.ExactLMCMixing
import ColdStartV13.VisitComplementDensity
import ColdStartV13.StandardAxiomAudit

/-! KL–Fisher at the original standard Gaussian reference. The density
under the integral is the genuine output law, not the input law or an
unnormalized surrogate. -/
namespace ColdStartV13.V0903SeedGaussianKL
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open GibbsCurvature ExactLMCMixing GibbsLikelihoodLogSobolev
open VisitComplementDensity RelativeDeBruijn
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem tilted (ell : E→ℝ) (hE : ContDiff ℝ 1 ell)
    (hI : Integrable (fun x=>Real.exp (ell x)) (stdGaussian E)) :
    klDiv ((stdGaussian E).tilted ell) (stdGaussian E) ≤
      (2:ℝ≥0∞)⁻¹*likelihoodFisher (stdGaussian E) ell := by
  let V := quadratic (E:=E) 1
  have hq : ContDiff ℝ 1 V := by
    change ContDiff ℝ 1 ((1/2:ℝ) • (fun x : E => ‖x‖^2))
    exact ContDiff.const_smul (1/2:ℝ) (contDiff_norm_sq ℝ (E:=E))
  have hD (x:E) : fderiv ℝ V x=innerSL ℝ x := by
    unfold V quadratic
    rw [fderiv_const_mul (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt,fderiv_norm_sq_apply]
    rw [two_nsmul,smul_add,←add_smul]
    norm_num
  have hLip : LipschitzWith 1 (fderiv ℝ V) := by
    rw [funext hD]
    have hIso : Isometry (innerSL ℝ (E:=E)) := by
      apply Isometry.of_dist_eq
      intro x y
      simp only [dist_eq_norm,←map_sub,innerSL_apply_norm]
    exact hIso.lipschitzWith
  have hγ : stdGaussian E=gibbs V := gaussian_eq_gibbs_quadratic
  have h4 : MemLp (id : E→E) 4 (gibbs V) :=
    hγ ▸ (IsGaussian.memLp_id (stdGaussian E) 4 (by norm_num))
  have h := gibbs_kl_tilted_le (V:=V) (ell:=ell) (m:=1) (B:=1)
    one_pos (by norm_num) hq.differentiable_one hLip (quadratic_strongConvex 1)
    (quadratic_integrable one_pos) h4 hE (hγ ▸ hI)
  rw [hγ]
  simpa only [mul_one,one_div,ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ)),
    ENNReal.ofReal_ofNat] using h

theorem actual (P : Measure E) [IsProbabilityMeasure P] (f : E→ℝ)
    (hf : ContDiff ℝ 1 f) (hpos : ∀x,0<f x) (hP : P=densityLaw volume f) :
    let ell := fun x=>Real.log (f x/stdDensity x)
    klDiv P (stdGaussian E) ≤ (2:ℝ≥0∞)⁻¹*
      (∫⁻ x,ENNReal.ofReal (‖fderiv ℝ ell x‖^2) ∂P) := by
  intro ell
  let Q := stdGaussian E
  have hρ : ContDiff ℝ 1 (fun x=>f x/stdDensity x) :=
    hf.div (stdDensity_contDiff.of_le (by norm_num)) (fun x=>(stdDensity_pos x).ne')
  have hℓ : ContDiff ℝ 1 ell := hρ.log (fun x=>(div_pos (hpos x) (stdDensity_pos x)).ne')
  have he (x:E) : Real.exp (ell x)=f x/stdDensity x :=
    Real.exp_log (div_pos (hpos x) (stdDensity_pos x))
  have hExp : Continuous (fun x : E=>Real.exp (ell x)) := Real.continuous_exp.comp hℓ.continuous
  have hW : Q.withDensity (fun x=>ENNReal.ofReal (Real.exp (ell x)))=P := by
    change (stdGaussian E).withDensity (fun x=>ENNReal.ofReal (Real.exp (ell x)))=P
    rw [stdGaussian_eq_densityLaw,hP]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal
      hExp.measurable.ennreal_ofReal]
    congr 1
    funext x
    change ENNReal.ofReal (stdDensity x) * ENNReal.ofReal (Real.exp (ell x)) = ENNReal.ofReal (f x)
    rw [←ENNReal.ofReal_mul (stdDensity_pos x).le,he,mul_comm (stdDensity x),div_mul_cancel₀ _ (stdDensity_pos x).ne']
  have hMass : (∫⁻ x,ENNReal.ofReal (Real.exp (ell x)) ∂Q)=1 := by
    rw [←setLIntegral_univ,←withDensity_apply _ MeasurableSet.univ,hW,measure_univ]
  have hN : ∀ᵐ x ∂Q,0≤Real.exp (ell x) := ae_of_all _ (fun _=>Real.exp_nonneg _)
  have hI : Integrable (fun x=>Real.exp (ell x)) Q :=
    ⟨hExp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hN).2 (hMass ▸ ENNReal.one_lt_top)⟩
  have hZ : (∫ x,Real.exp (ell x) ∂Q)=1 := by
    have h := (ofReal_integral_eq_lintegral_ofReal hI hN).trans hMass
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _=>Real.exp_nonneg _)),ENNReal.toReal_one]
      using congrArg ENNReal.toReal h
  have hTilt : Q.tilted ell=P := by
    unfold Measure.tilted
    simpa only [hZ,div_one] using hW
  have h := tilted ell hℓ hI
  change klDiv (Q.tilted ell) Q≤(2:ℝ≥0∞)⁻¹*
    (∫⁻ x,ENNReal.ofReal (‖fderiv ℝ ell x‖^2) ∂(Q.tilted ell)) at h
  rw [hTilt] at h
  exact h

end
end ColdStartV13.V0903SeedGaussianKL

#assert_standard_axioms ColdStartV13.V0903SeedGaussianKL.actual
#print axioms ColdStartV13.V0903SeedGaussianKL.actual
