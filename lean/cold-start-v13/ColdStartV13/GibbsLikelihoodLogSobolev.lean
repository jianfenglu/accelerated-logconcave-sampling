import ColdStartV13.GibbsDensityLogSobolev

/-!
# KL–Fisher logarithmic Sobolev for genuine C¹ likelihood ratios

The square-root normalized likelihood is an actual finite-energy test.
The lemma needs no second derivatives, moment or bounded-score assumptions
on the numerator. Extended KL and Fisher handle the infinite-energy case.
-/

namespace ColdStartV13.GibbsLikelihoodLogSobolev

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.WeightedGibbsEntropy ColdStartV13.GibbsDensityLogSobolev
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Exact extended-valued Fisher energy for a genuine tilted law. -/
def likelihoodFisher (q : Measure E) (ell : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ell x‖^2) ∂(q.tilted ell)

/-- Function-form log-Sobolev implies exact KL–Fisher on every C¹ positive
likelihood ratio; there is no regularity condition beyond C¹ on that ratio. -/
theorem kl_tilted_le_of_densityLogSobolev (q : Measure E) [IsProbabilityMeasure q]
    {m : ℝ} (hm : 0 < m)
    (hLSI : ∀ (f : E → ℝ), ContDiff ℝ 1 f → MemLp f 2 q →
      MemLp (fderiv ℝ f) 2 q →
      Integrable (fun x => f x^2 * Real.log (f x^2)) q ∧
        weightEntropy q (fun x => f x^2) ≤ (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂q))
    {ell : E → ℝ} (he : ContDiff ℝ 1 ell)
    (hP : Integrable (fun x => Real.exp (ell x)) q) :
    klDiv (q.tilted ell) q ≤ ENNReal.ofReal (1/(2*m))*likelihoodFisher q ell := by
  let p := q.tilted ell
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hP
  let u := fun x => ‖fderiv ℝ ell x‖^2
  let Z := ∫ x, Real.exp (ell x) ∂q
  by_cases hF : likelihoodFisher q ell = ⊤
  · rw [hF,ENNReal.mul_top (by positivity)]
    exact le_top
  have hZ : 0 < Z := integral_exp_pos hP
  let h := Real.sqrt Z
  have hh : 0 < h := Real.sqrt_pos.mpr hZ
  let f := fun x => Real.exp (ell x/2)/h
  have hf : ContDiff ℝ 1 f := (Real.contDiff_exp.comp (he.div_const 2)).div_const h
  have hU (x : E) : 0 ≤ u x := sq_nonneg _
  have hUC : Continuous u := (he.continuous_fderiv one_ne_zero).norm.pow 2
  have hUI : Integrable u p := by
    refine ⟨hUC.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hU)).2 ?_⟩
    exact lt_top_iff_ne_top.mpr hF
  have hUp := (integrable_tilted_iff hP u).mp hUI
  have hsq (x : E) : f x^2 = Real.exp (ell x)/Z := by
    unfold f h
    rw [div_pow,Real.sq_sqrt hZ.le,pow_two,← Real.exp_add]
    congr 2
    ring
  have hfi : Integrable (fun x => f x^2) q := by
    simp_rw [hsq]
    exact hP.div_const _
  have hf2 : MemLp f 2 q := by
    apply (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).2
    simpa only [Real.norm_eq_abs,sq_abs] using hfi
  have hdf (x : E) : fderiv ℝ f x = (f x/2) • fderiv ℝ ell x := by
    have hd := (((he.differentiable one_ne_zero x).hasFDerivAt.mul_const (2:ℝ)⁻¹).exp).mul_const h⁻¹
    have hhf : (fun z => Real.exp (ell z * (2:ℝ)⁻¹) * h⁻¹) = f := by
      funext z
      simp only [f,div_eq_mul_inv]
    rw [hhf] at hd
    rw [hd.fderiv]
    ext a
    simp only [smul_apply,smul_eq_mul]
    unfold f
    ring
  have hE (x : E) : ‖fderiv ℝ f x‖^2 = ((Real.exp (ell x) / Z) * u x)/4 := by
    rw [hdf,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,hsq]
    dsimp only [u]
    ring
  have hdfI : Integrable (fun x => ‖fderiv ℝ f x‖^2) q := by
    simp_rw [hE]
    convert (hUp.div_const Z).div_const 4 using 1
    funext x
    simp only [smul_eq_mul]
    ring
  have hdf2 : MemLp (fderiv ℝ f) 2 q :=
    (memLp_two_iff_integrable_sq_norm (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable).2 hdfI
  have hmass : ∫ x, f x^2 ∂q = 1 := by
    simp_rw [hsq]
    rw [integral_div,div_self hZ.ne']
  have hEeq : (∫ x, ‖fderiv ℝ f x‖^2 ∂q) = (∫ x, u x ∂p)/4 := by
    rw [show p = q.tilted ell by rfl,integral_tilted,← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simpa only [smul_eq_mul] using hE x
  obtain ⟨hIe,hEl⟩ := hLSI f hf hf2 hdf2
  have hpac : p ≪ q := tilted_absolutelyContinuous _ _
  have hllr : llr p q =ᵐ[p] (fun x => Real.log (f x^2)) := hpac.ae_le (by
    have hh := log_rnDeriv_tilted_left_self hP
    filter_upwards [hh] with x hx
    rw [hsq,Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp]
    exact hx)
  have hIl : Integrable (fun x => Real.log (f x^2)) p := by
    apply (integrable_tilted_iff hP _).2
    convert hIe.const_mul Z using 1
    funext x
    rw [smul_eq_mul,hsq]
    field_simp [hZ.ne']
  have hIK : Integrable (llr p q) p := hIl.congr hllr.symm
  have hEq : (klDiv p q).toReal = weightEntropy q (fun x => f x^2) := by
    rw [toReal_klDiv_of_measure_eq hpac (by rw [measure_univ,measure_univ]),
      integral_congr_ae hllr,weightEntropy,hmass,Real.log_one,mul_zero,sub_zero]
    rw [show p = q.tilted ell by rfl,integral_tilted]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change (Real.exp (ell x)/Z)*Real.log (f x^2) = f x^2*Real.log (f x^2)
      rw [← hsq])
  have hIt : ENNReal.ofReal (∫ x, u x ∂p) = likelihoodFisher q ell :=
    ofReal_integral_eq_lintegral_ofReal hUI (Eventually.of_forall hU)
  have hK : klDiv p q ≠ ⊤ := by rw [klDiv_of_ac_of_integrable hpac hIK]; exact ENNReal.ofReal_ne_top
  change klDiv p q ≤ _
  rw [← ENNReal.ofReal_toReal hK,← hIt,← ENNReal.ofReal_mul (by positivity),hEq]
  apply ENNReal.ofReal_le_ofReal
  rw [hEeq] at hEl
  exact hEl.trans_eq (by ring)

/-- The sharp KL–Fisher inequality for a genuine C¹ likelihood relative to
a C¹,¹ strongly log-concave reference Gibbs law. -/
theorem gibbs_kl_tilted_le {V ell : E → ℝ} [Nontrivial E]
    {m : ℝ} {B : ℝ≥0} (hm : 0 < m) (hmB : m ≤ (B:ℝ))
    (hV : Differentiable ℝ V) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hV4 : MemLp (id : E → E) 4 (gibbs V))
    (hEll : ContDiff ℝ 1 ell)
    (hIT : Integrable (fun x => Real.exp (ell x)) (gibbs V)) :
    klDiv ((gibbs V).tilted ell) (gibbs V) ≤
      ENNReal.ofReal (1/(2*m))*likelihoodFisher (gibbs V) ell := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  exact kl_tilted_le_of_densityLogSobolev (gibbs V) hm
    (fun _ hf hf2 hdf2 => gibbs_density_logSobolev_C1 hm hmB hf hf2 hdf2 hV hBV hsc hIV hV4)
    hEll hIT

end
end ColdStartV13.GibbsLikelihoodLogSobolev
