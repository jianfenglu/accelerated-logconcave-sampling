import ColdStartV13.VisitGaussianHaarDominator
import ColdStartV13.VisitFiniteGaussianProjection
import ColdStartV13.PolynomialMoment
import ColdStartV13.StandardAxiomAudit

/-! Local moment justification for the genuine time-dependent densities.
The (possibly dimension-dependent) constants are used only for integrability,
never to pay the terminal projection. The statement works also in the
sup norm of the native product chart. -/
namespace ColdStartV13.V0903ClockTameMoments
open MeasureTheory Real
open ExponentialSquareMoment (HasMoment)
open PolynomialMoment (integrable_one_add_norm_pow)
open VisitFiniteGaussianProjection (TameRatio)
open VisitGaussianHaarDominator (poly_gaussian_int)
open VisitNativeDensityIBP (density_integrable)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
  [MeasurableSpace E][BorelSpace E]

theorem actual (m:Measure E)[m.IsAddHaarMeasure](f:E→ℝ)(hf:ContDiff ℝ 2 f)(ht:TameRatio f 1):
    let μ:=densityLaw m f
    HasMoment μ ∧ (∫⁻ z,ENNReal.ofReal (‖fderiv ℝ (Real.log ∘ f) z‖^4) ∂μ)≠⊤:=by
  intro μ
  obtain ⟨_,U,L,a,b,D,hU,hL,ha,_,_,up,lo,grad⟩:=ht
  have pos (x:E):0<f x:=(mul_pos hL (exp_pos _)).trans_le (lo x)
  have hμ:HasMoment μ:=by
    refine ⟨a/2,by positivity,?_⟩
    apply (density_integrable m f _ hf.continuous.measurable (fun x=>(pos x).le)).2
    have i:Integrable (fun x:E=>Real.exp (-(a/2)*‖x‖^2)) m:=by
      simpa only [pow_zero,mul_one] using poly_gaussian_int m (a/2) (by positivity) 0
    apply (i.const_mul U).mono' (hf.continuous.measurable.mul (by fun_prop)).aestronglyMeasurable
    apply ae_of_all;intro x
    change ‖f x*Real.exp (a/2*‖x‖^2)‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (pos x).le (exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_right (up x) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  have bd(x:E):‖fderiv ℝ (Real.log ∘ f) x‖≤D*(1+‖x‖):=by
    change ‖fderiv ℝ (fun z=>Real.log (f z)) x‖≤_
    rw [(((hf.differentiable (by norm_num) x).hasFDerivAt).log (pos x).ne').fderiv,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos x).le)]
    have e:=mul_le_mul_of_nonneg_left (grad x) (inv_nonneg.mpr (pos x).le)
    simp only [pow_one] at e
    exact e.trans_eq (by field_simp [(pos x).ne'])
  have c:Continuous (fderiv ℝ (Real.log ∘ f)):=(hf.log (fun z=>(pos z).ne')).continuous_fderiv (by norm_num)
  have it:Integrable (fun z=>‖fderiv ℝ (Real.log ∘ f) z‖^4) μ:=by
    apply ((integrable_one_add_norm_pow hμ 4).const_mul (D^4)).mono' (c.norm.pow 4).aestronglyMeasurable
    apply ae_of_all;intro x
    change ‖‖fderiv ℝ (Real.log ∘ f) x‖^4‖≤_
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (bd x) 4).trans_eq (mul_pow _ _ _)
  exact ⟨hμ,(lintegral_ofReal_ne_top_iff_integrable (c.norm.pow 4).aestronglyMeasurable
    (ae_of_all _ (fun z=>pow_nonneg (norm_nonneg _) 4))).2 it⟩

end
end ColdStartV13.V0903ClockTameMoments
#assert_standard_axioms ColdStartV13.V0903ClockTameMoments.actual
