import ColdStartV13.GibbsLowerCurvatureLogSobolev
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Canonical square-root densities, including vanishing densities

An actual normalized density f² relative to Gibbs need not be a positive
likelihood tilt. We identify its canonical KL and true relative score
energy with those of the C¹ nonnegative square root. At zeroes Fermat's
theorem gives zero differential, so there is no missing Fisher contribution.
-/

namespace ColdStartV13.GibbsSquareRootLogSobolev

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.WeightedGibbsEntropy
open ColdStartV13.GibbsLowerCurvatureLogSobolev ColdStartV13.GibbsMode
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
def squareRootDensityLaw (q : Measure E) (f : E → ℝ) : Measure E :=
  q.withDensity (fun x => ENNReal.ofReal (f x^2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem root_score_norm (f : E → ℝ) (hf : Differentiable ℝ f)
    (hf₀ : ∀ x, 0 ≤ f x) (x : E) :
    f x^2 * ‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2 = 4*‖fderiv ℝ f x‖^2 := by
  by_cases hz : f x = 0
  · have hmin : IsLocalMin f x := Eventually.of_forall fun y => by rw [hz]; exact hf₀ y
    rw [hmin.fderiv_eq_zero,hz]
    simp
  have hd : HasFDerivAt (fun z => f z^2) ((2*f x) • fderiv ℝ f x) x := by
    convert (hf x).hasFDerivAt.mul (hf x).hasFDerivAt using 1
    · funext z
      rw [pow_two]
      rfl
    · ext v
      simp only [smul_apply,smul_eq_mul,add_apply]
      ring
  rw [(hd.log (pow_ne_zero _ hz)).fderiv,smul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [hz]
  ring

/-- Genuine KL & Fisher identities for a normalized nonnegative C¹ root.
The KL assertion is finite when its corresponding weight entropy is
integrable. No positivity floor enters either equality. -/
theorem squareRootDensity_kl_fisher (q : Measure E) [IsProbabilityMeasure q]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hf₀ : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 q) (hmass : ∫ x, f x^2 ∂q = 1)
    (he : Integrable (fun x => f x^2 * Real.log (f x^2)) q) :
    let p := squareRootDensityLaw q f
    IsProbabilityMeasure p ∧ klDiv p q ≠ ⊤ ∧
      (klDiv p q).toReal = weightEntropy q (fun x => f x^2) ∧
      (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2) ∂p) =
        4*(∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂q) := by
  let z := fun x => ENNReal.ofReal (f x^2)
  let p := squareRootDensityLaw q f
  have hz : Measurable z := ((hf.continuous.pow 2).measurable).ennreal_ofReal
  have hzt (x : E) : z x ≠ ∞ := ENNReal.ofReal_ne_top
  have hc (x : E) : (z x).toReal = f x^2 := ENNReal.toReal_ofReal (sq_nonneg _)
  let : IsProbabilityMeasure p := ⟨by
    change q.withDensity z univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf2.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _),hmass]
    simp⟩
  have hap : p ≪ q := withDensity_absolutelyContinuous q z
  have hll : llr p q =ᵐ[p] fun x => Real.log (f x^2) := by
    have hr := hap.ae_le (Measure.rnDeriv_withDensity q hz)
    filter_upwards [hr] with x hx
    change Real.log (((q.withDensity z).rnDeriv q x).toReal) = Real.log (f x^2)
    rw [hx,hc]
  have hi : Integrable (fun x => Real.log (f x^2)) p := by
    change Integrable _ (q.withDensity z)
    apply (integrable_withDensity_iff_integrable_smul₀' hz.aemeasurable
      (Eventually.of_forall fun x => lt_top_iff_ne_top.mpr (hzt x))).2
    simpa only [hc,smul_eq_mul] using he
  have hIk := hi.congr hll.symm
  refine ⟨inferInstance,klDiv_ne_top hap hIk,?_,?_⟩
  · rw [toReal_klDiv_of_measure_eq hap (by rw [measure_univ,measure_univ]),
      integral_congr_ae hll,weightEntropy,hmass,Real.log_one,mul_zero,sub_zero]
    change (∫ x, Real.log (f x^2) ∂(q.withDensity z)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hz.aemeasurable
      (Eventually.of_forall fun x => lt_top_iff_ne_top.mpr (hzt x))]
    simp only [hc,smul_eq_mul]
  · let g := fun x => ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2)
    have hg : Measurable g :=
      ((measurable_fderiv ℝ (fun z : E => Real.log (f z^2))).norm.pow_const 2).ennreal_ofReal
    change (∫⁻ x, g x ∂(q.withDensity z)) = _
    have hg' : Measurable (fun x => ENNReal.ofReal (‖fderiv ℝ f x‖^2)) :=
      (((hf.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal)
    rw [lintegral_withDensity_eq_lintegral_mul q hz hg,← lintegral_const_mul 4 hg']
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (f x^2)*ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2) =
      4*ENNReal.ofReal (‖fderiv ℝ f x‖^2)
    rw [← ENNReal.ofReal_mul (sq_nonneg _),root_score_norm f (hf.differentiable one_ne_zero) hf₀ x,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num

/-- The source KL–Fisher inequality, including densities which vanish,
on the classical C¹ nonnegative square-root domain. -/
theorem gibbs_kl_squareRootDensity_lowerOnly [Nontrivial E] {W f : E → ℝ}
    {m : ℝ} (hm : 0 < m) (hW : Continuous W) (hsc : StrongConvexOn univ m W)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (gibbs W)) (hmass : ∫ x, f x^2 ∂(gibbs W) = 1)
    (hdf2 : MemLp (fderiv ℝ f) 2 (gibbs W)) :
    let p := squareRootDensityLaw (gibbs W) f
    klDiv p (gibbs W) ≤ ENNReal.ofReal (1/(2*m)) *
      (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2) ∂p) := by
  let q := gibbs W
  let p := squareRootDensityLaw q f
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  let : IsProbabilityMeasure q := gibbs_probability (gibbs_integrable_of_mode hm hsc hW y hy)
  obtain ⟨he,hle⟩ := gibbs_density_logSobolev_lowerOnly hm hW hsc hf hf2 hdf2
  obtain ⟨_,hkt,hk,hi⟩ := squareRootDensity_kl_fisher q hf hf₀ hf2 hmass he
  have hI : Integrable (fun x => ‖fderiv ℝ f x‖^2) q :=
    (memLp_two_iff_integrable_sq_norm hdf2.aestronglyMeasurable).mp hdf2
  change klDiv p q ≤ _
  rw [← ENNReal.ofReal_toReal hkt,hk,hi,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _),
    show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact hle.trans_eq (by ring)

end
end ColdStartV13.GibbsSquareRootLogSobolev
