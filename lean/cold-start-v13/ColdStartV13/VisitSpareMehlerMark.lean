
import ColdStartV13.ExactLMCMixing
import ColdStartV13.KineticGaussianEndpoints
import ColdStartV13.GaussianObservation
import ColdStartV13.GaussianGibbsIBP
import ColdStartV13.GainHeatTiltLaw
import ColdStartV13.OUIntegratedMark
import ColdStartV13.RetainedWarmLikelihood
import ColdStartV13.VisitMomentumSemigroup

/-! Exact canonical OU mark for the source's subunit Gaussian observation.
The physical upper momentum law enters as a genuine likelihood tilt.
The posterior is the shifted reference Gaussian tilted by that same
likelihood; no projection or normalized-score equality is assumed. -/
namespace ColdStartV13.VisitSpareMehlerMark
open Set Filter MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.ExactLMCMixing ColdStartV13.GibbsCurvature ColdStartV13.GaussianGibbsIBP
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ApproxLMCTransfer
open ColdStartV13.GaussianSobolev (V)
open scoped ENNReal InnerProduct
open private gaussian_density from ColdStartV13.KineticGaussianEndpoints
open private tilted_const_add from ColdStartV13.GainHeatTiltLaw
open private clock_pos from ColdStartV13.OUIntegratedMark
noncomputable section

private theorem density_normalization {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (ℓ : A→ℝ) (hℓ : Measurable ℓ)
    (hMass : (∫⁻ x, ENNReal.ofReal (Real.exp (ℓ x)) ∂ν)=1) :
    Integrable (fun x => Real.exp (ℓ x)) ν ∧
      (∫ x,Real.exp (ℓ x) ∂ν)=1 ∧
      ν.tilted ℓ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x))) := by
  have hI : Integrable (fun x => Real.exp (ℓ x)) ν := by
    refine (integrable_toReal_of_lintegral_ne_top hℓ.exp.ennreal_ofReal.aemeasurable
      (hMass ▸ ENNReal.one_ne_top)).congr (ae_of_all _ fun x => ENNReal.toReal_ofReal (by positivity))
  have hone : (∫ x,Real.exp (ℓ x) ∂ν)=1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => Real.exp_nonneg (ℓ x))
    rw [hMass] at h
    have h₀ : 0≤(∫ x,Real.exp (ℓ x) ∂ν) := integral_nonneg fun _ => Real.exp_nonneg _
    simpa only [ENNReal.toReal_ofReal h₀,ENNReal.toReal_one] using congrArg ENNReal.toReal h
  exact ⟨hI,hone,by unfold Measure.tilted; simp only [hone,div_one]⟩

section Reference
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "Γ" => stdGaussian E

theorem retained_law_likelihood_tilt (μ : Measure E) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) :
    Integrable (fun x => Real.exp (ell μ β x)) Γ ∧ retainedLaw μ β = (Γ).tilted (ell μ β) := by
  let ν := retainedLaw μ β
  have hν : IsProbabilityMeasure ν := by
    unfold ν retainedLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := retainedLaw_eq_tilted_reference_density μ hβ
  have hMass : (∫⁻ x, ENNReal.ofReal (Real.exp (ell μ β x)) ∂Γ)=1 := by
    rw [← Measure.restrict_univ (μ:=Γ), ← withDensity_apply _ MeasurableSet.univ, ← h]
    exact (measure_univ (μ:=ν))
  obtain ⟨hI,_,hT⟩ := density_normalization Γ (ell μ β) (ell_contDiff μ hβ).continuous.measurable hMass
  exact ⟨hI,h.trans hT.symm⟩

private theorem gaussianStep_tilt (b : ℝ) (hb : 0<b) (m : E) :
    gaussianStep id (b^2) m =
      (volume : Measure E).tilted (fun x => -‖x-m‖^2/(2*b^2)) := by
  let C := GaussianPosterior.prefactor E b
  let W := fun x : E => Real.log C + -‖x-m‖^2/(2*b^2)
  have hc : 0<C := by unfold C GaussianPosterior.prefactor; positivity
  have hGamma : gaussianStep id (b^2) m = (volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (Real.exp (W x))) := by
    rw [gaussian_density hb m]
    congr 1
    funext x
    simp only [W,C,Real.exp_add,Real.exp_log hc,GaussianPosterior.weight]
  let Q : Measure E := gaussianStep id (b^2) m
  let : IsMarkovKernel (gaussianStep (id : E→E) (b^2)) := gaussianStep_markov id measurable_id _
  have hQ : (∫⁻ x, ENNReal.ofReal (Real.exp (W x)) ∂(volume:Measure E))=1 := by
    rw [← Measure.restrict_univ (μ:=(volume:Measure E)),← withDensity_apply _ MeasurableSet.univ,← hGamma]
    exact (measure_univ (μ:=Q))
  obtain ⟨_,_,hN⟩ := density_normalization volume W (by unfold W; fun_prop) hQ
  exact hGamma.trans (hN.symm.trans (tilted_const_add _ _ _))

theorem std_reference_ou_posterior {t : ℝ} (ht : 0<t) (y : E) :
    GaussianConvolution.posterior Γ (√(clock t)) (Real.exp t • y) =
      (Γ).map (fun w => Real.exp (-t) • y+√(1-(Real.exp (-t))^2) • w) := by
  let α := Real.exp (-t)
  let v := 1-α^2
  let σ := √v
  let s := clock t
  have hα : 0<α := Real.exp_pos _
  have hα₁ : α<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hv : 0<v := by dsimp [v]; nlinarith [mul_pos (sub_pos.mpr hα₁) (show 0<1+α by positivity)]
  have hσ : 0<σ := Real.sqrt_pos.mpr hv
  have hs : 0<s := clock_pos ht
  have hσ₂ : σ^2=v := Real.sq_sqrt hv.le
  have hαT : α*Real.exp t=1 := by
    dsimp [α]
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hExp2 : Real.exp (2*t) = (Real.exp t)^2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hvs : α^2*s=v := by
    change α^2*(Real.exp (2*t)-1)=1-α^2
    rw [hExp2,mul_sub,← mul_pow,hαT,one_pow,mul_one]
  have hu : σ^2+α^2=1 := by rw [hσ₂]; unfold v; ring
  conv_lhs =>
    rw [gaussian_eq_gibbs_quadratic]
    change GaussianConvolution.posterior (GaussianGibbsIBP.gibbs (quadratic (E:=E) 1))
      (√s) (Real.exp t • y)
    rw [posterior_eq_gibbs_precision (quadratic 1) (quadratic_integrable one_pos), Real.sq_sqrt hs.le]
  have hSquare (x : E) : -quadratic 1 x - ‖x-Real.exp t • y‖^2/(2*s) =
      -‖y‖^2/2 + -‖x-α • y‖^2/(2*σ^2) := by
    have h := GaussianObservation.completeSquare (1:ℝ) α σ one_pos hσ hu x y
    have he : y-α • x = -(α • (x-Real.exp t • y)) := by
      rw [smul_sub,smul_smul,hαT,one_smul,neg_sub]
    have hfrac : ‖y-α • x‖^2/(2*σ^2) = ‖x-Real.exp t • y‖^2/(2*s) := by
      rw [he,norm_neg,norm_smul,Real.norm_of_nonneg hα.le,mul_pow,hσ₂,← hvs]
      field_simp [hs.ne',hα.ne']
    simp only [one_mul,one_pow,div_one] at h
    rw [hfrac] at h
    unfold quadratic
    convert h using 1 <;> ring
  have hEq : (fun x : E => -(quadratic 1 x + (s⁻¹/2)*‖x-Real.exp t • y‖^2)) =
      fun x => -‖y‖^2/2 + -‖x-α • y‖^2/(2*σ^2) := by
    funext x
    rw [← hSquare]
    ring
  change (volume : Measure E).tilted (fun x : E => -(quadratic 1 x + (s⁻¹/2)*‖x-Real.exp t • y‖^2))
    = (Γ).map (fun w => α • y+σ • w)
  rw [hEq,tilted_const_add, ← gaussianStep_tilt σ hσ (α • y), gaussianStep_apply id measurable_id,
    Real.sqrt_sq hσ.le]
  rfl

theorem actual_upper_ou_posterior {t β : ℝ} (ht : 0<t)
    (μ : Measure E) [IsProbabilityMeasure μ] (hβ : β^2<1) (y : E) :
    GaussianConvolution.posterior (retainedLaw μ β) (√(clock t)) (Real.exp t • y) =
      ((Γ).map (fun w => Real.exp (-t) • y+√(1-(Real.exp (-t))^2) • w)).tilted (ell μ β) := by
  obtain ⟨hℓ,hLaw⟩ := retained_law_likelihood_tilt μ hβ
  rw [hLaw, GaussianConvolution.posterior]
  have hw : Integrable (fun x : E =>
      Real.exp (-‖x-Real.exp t • y‖^2/(2*(√(clock t))^2))) Γ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  rw [tilted_comm hℓ hw]
  have h := std_reference_ou_posterior (E:=E) ht y
  unfold GaussianConvolution.posterior at h
  rw [h]

/-- Canonical OU mark for a genuine upper Gaussian observation, as an exact
Mehler likelihood quotient written on the affine posterior Gaussian. -/
theorem actual_upper_ou_mark {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {t β : ℝ} (ht : 0<t)
    (μ : Measure E) [IsProbabilityMeasure μ] (hβ : β^2<1) (y : E)
    (f : E→F) (hf : StronglyMeasurable f) :
    let x := fun w : E => Real.exp (-t) • y+√(1-(Real.exp (-t))^2) • w
    ouMark (retainedLaw μ β) f t y =
      (∫ w, (Real.exp (ell μ β (x w)) /
        (∫ u,Real.exp (ell μ β (x u)) ∂Γ)) • f (x w) ∂Γ) := by
  intro x
  unfold ouMark heatMark
  rw [actual_upper_ou_posterior ht μ hβ y,integral_tilted]
  have hx : Measurable x := by unfold x; fun_prop
  have hℓ := (ell_contDiff μ hβ).continuous.measurable
  have hNorm : (∫ u,Real.exp (ell μ β u) ∂(Γ).map x)=
      ∫ u,Real.exp (ell μ β (x u)) ∂Γ :=
    integral_map hx.aemeasurable hℓ.exp.aestronglyMeasurable
  change (∫ z, (Real.exp (ell μ β z)/(∫ u,Real.exp (ell μ β u) ∂(Γ).map x)) • f z ∂(Γ).map x) = _
  rw [hNorm]
  exact integral_map hx.aemeasurable (((hℓ.exp.div_const _).stronglyMeasurable.smul hf).aestronglyMeasurable)

end Reference
end
end ColdStartV13.VisitSpareMehlerMark

#print axioms ColdStartV13.VisitSpareMehlerMark.retained_law_likelihood_tilt
#print axioms ColdStartV13.VisitSpareMehlerMark.std_reference_ou_posterior
#print axioms ColdStartV13.VisitSpareMehlerMark.actual_upper_ou_posterior
#print axioms ColdStartV13.VisitSpareMehlerMark.actual_upper_ou_mark
