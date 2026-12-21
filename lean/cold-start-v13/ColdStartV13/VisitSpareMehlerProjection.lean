
import ColdStartV13.VisitSpareMehlerDerivative
import ColdStartV13.GaussianObservationTwo
import ColdStartV13.VisitGainFamilyObservation
import ColdStartV13.KineticReferencePair
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Genuine lower-gain likelihood and normalized score projection for a
Gaussian retained fibre. The proof transports the upper likelihood
through the exact orthogonal reflection of the two independent rows. -/
namespace ColdStartV13.VisitSpareMehlerProjection
open Set MeasureTheory ProbabilityTheory InnerProductSpace Filter Real
open ColdStartV13.GaussianObservationTwo ColdStartV13.ExactLMCMixing
open ColdStartV13.GibbsCurvature ColdStartV13.Reuse.Samplinglib.RadonNikodym
open ColdStartV13.VisitGainFamilyObservation ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitSpareMehlerMark ColdStartV13.VisitSpareMehlerDerivative
open ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianSobolev (V)
open scoped ENNReal InnerProduct
open private rotate_apply from ColdStartV13.GaussianObservationTwo
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => (stdGaussian X)

def readReflection (a σ : ℝ) (z : X×X) : X×X :=
  (a • z.1+σ • z.2,σ • z.1-a • z.2)

theorem readReflection_involutive (a σ : ℝ) (h : a^2+σ^2=1) :
    Function.Involutive (readReflection (I:=I) a σ) := by
  intro z
  apply Prod.ext
  · change a • (a • z.1+σ • z.2)+σ • (σ • z.1-a • z.2) = z.1
    simp only [smul_add,smul_sub,smul_smul,mul_comm σ a]
    calc
      _ = (a*a+σ*σ) • z.1 := by rw [add_smul]; abel
      _ = z.1 := by rw [← pow_two,← pow_two,h,one_smul]
  · change σ • (a • z.1+σ • z.2)-a • (σ • z.1-a • z.2) = z.2
    simp only [smul_add,smul_sub,smul_smul,mul_comm σ a]
    calc
      _ = (a*a+σ*σ) • z.2 := by rw [add_smul]; abel
      _ = z.2 := by rw [← pow_two,← pow_two,h,one_smul]

def reflectionEquiv (a σ : ℝ) (h : a^2+σ^2=1) : (X×X) ≃ᵐ (X×X) where
  toEquiv := ⟨readReflection a σ,readReflection a σ,readReflection_involutive a σ h,
    readReflection_involutive a σ h⟩
  measurable_toFun := by change Measurable (readReflection a σ); unfold readReflection; fun_prop
  measurable_invFun := by change Measurable (readReflection a σ); unfold readReflection; fun_prop

theorem readReflection_standard (a σ : ℝ) (h : a^2+σ^2=1) :
    ((Γ).prod Γ).map (readReflection a σ) = (Γ).prod Γ := by
  let N := fun z : X×X => (z.1,-z.2)
  have hN : Measurable N := by unfold N; fun_prop
  have hA : (Γ).map (fun x : X => -x) = Γ :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E:=X))
  have hProd : ((Γ).prod Γ).map N = (Γ).prod Γ := by
    have hh := Measure.map_prod_map Γ Γ measurable_id
      (show Measurable (fun x : X => -x) by fun_prop)
    rw [Measure.map_id,hA] at hh
    exact hh.symm
  have hR : readReflection a σ = (rotate (E:=X) a σ) ∘ N := by
    funext z
    rw [Function.comp_apply,rotate_apply]
    simp [readReflection,N,smul_neg,sub_eq_add_neg]
  rw [hR,← Measure.map_map (rotate a σ).continuous.measurable hN,hProd]
  exact stdGaussian_prod_rotate a σ h

theorem reflection_weighted_marginal (a σ : ℝ) (h : a^2+σ^2=1)
    (f : X→ℝ≥0∞) (hf : Measurable f) :
    (((Γ).withDensity f).prod Γ).map (fun z : X×X => a • z.1+σ • z.2) =
      (Γ).withDensity (fun y => ∫⁻ w,f (a • y+σ • w) ∂Γ) := by
  let T := reflectionEquiv (I:=I) a σ h
  let w := fun p : X×X => f (a • p.1+σ • p.2)
  have hw : Measurable w := hf.comp (by fun_prop)
  have ha : (fun z : X×X => a • z.1+σ • z.2) = Prod.fst ∘ T := rfl
  have hP : ((Γ).prod Γ).map T = (Γ).prod Γ := readReflection_standard a σ h
  rw [ha,← Measure.map_map measurable_fst T.measurable,prod_withDensity_left hf]
  have hPush := measurableEquiv_map_withDensity T ((Γ).prod Γ)
    (show Measurable (fun z : X×X => f z.1) from hf.comp measurable_fst)
  rw [hPush,hP]
  change (((Γ).prod Γ).withDensity w).map Prod.fst = (Γ).withDensity _
  ext1 S hS
  have hpre : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set X) := by ext p; simp
  rw [Measure.map_apply measurable_fst hS,withDensity_apply _ (measurable_fst hS),
    withDensity_apply _ hS,hpre,← Measure.restrict_prod_eq_prod_univ,lintegral_prod _ hw.aemeasurable]

theorem actual_lower_gain_likelihood (μ : Measure X) [IsProbabilityMeasure μ] {a β : ℝ}
    (ha : 0<a) (ha₁ : a<1) (hβ₀ : 0<β) (hβ : β^2<1) (y : X) :
    Real.exp (ell μ (a*β) y) = mehlerNormalizer μ β a √(1-a^2) y := by
  let σ := √(1-a^2)
  have hA : a^2<1 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (show 0<1+a by positivity)]
  have hσ₂ : σ^2=1-a^2 := Real.sq_sqrt (sub_nonneg.mpr hA.le)
  have hσ : σ^2<1 := by rw [hσ₂]; nlinarith [sq_pos_of_pos ha]
  have hUnit : a^2+σ^2=1 := by rw [hσ₂]; ring
  have hβ₁ : β<1 := by nlinarith only [hβ,sq_nonneg (β-1)]
  have hab : a*β≤β := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁.le hβ₀.le
  have hAb : (a*β)^2<1 := (pow_le_pow_left₀ (mul_nonneg ha.le hβ₀.le) hab 2).trans_lt hβ
  have hLow := gain_lower_law_from_upper μ (mul_pos ha hβ₀) hab hβ₁.le
  rw [mul_div_cancel_right₀ a hβ₀.ne'] at hLow
  change retainedLaw μ (a*β) =
    ((retainedLaw μ β).prod Γ).map (fun p : X×X => a • p.1+σ • p.2) at hLow
  let f := fun x : X => ENNReal.ofReal (Real.exp (ell μ β x))
  have hf : Measurable f := (ell_contDiff μ hβ).continuous.measurable.exp.ennreal_ofReal
  rw [retainedLaw_eq_tilted_reference_density μ hβ] at hLow
  change _ = (((Γ).withDensity f).prod Γ).map (fun p : X×X => a • p.1+σ • p.2) at hLow
  rw [reflection_weighted_marginal a σ hUnit f hf] at hLow
  have hInt (x : X) := (mehler_normalizer_hasFDerivAt μ hβ ha.le ha₁.le hσ x).1
  have hReal (x : X) : (∫⁻ w,f (a • x+σ • w) ∂Γ) =
      ENNReal.ofReal (mehlerNormalizer μ β a σ x) := by
    exact (ofReal_integral_eq_lintegral_ofReal (hInt x) (ae_of_all _ fun _ => Real.exp_nonneg _)).symm
  simp_rw [hReal] at hLow
  rw [retainedLaw_eq_tilted_reference_density μ hAb] at hLow
  have hC : Continuous (mehlerNormalizer μ β a σ) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (mehler_normalizer_hasFDerivAt μ hβ ha.le ha₁.le hσ x).2.2.continuousAt)
  have hE := (ell_contDiff μ hAb).continuous
  have hae := (withDensity_eq_iff_of_sigmaFinite hE.measurable.exp.ennreal_ofReal.aemeasurable
    hC.measurable.ennreal_ofReal.aemeasurable).mp hLow
  have hAC : (volume : Measure X) ≪ Γ := by
    rw [gaussian_eq_gibbs_quadratic,GibbsCurvature.gibbs]
    exact absolutelyContinuous_tilted (quadratic_integrable (E:=X) one_pos)
  have hae' := (hAC.ae_eq hae).mono fun x hx => by
    have hN : 0≤mehlerNormalizer μ β a σ x := integral_nonneg fun _ => Real.exp_nonneg _
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) hN).mp hx
  have hEq := ((Real.continuous_exp.comp hE).ae_eq_iff_eq (volume : Measure X) hC).mp hae'
  exact congrFun hEq y

/-- The true lower Gaussian relative score, tested on each direction. -/
theorem actual_lower_score_projected (μ : Measure X) [IsProbabilityMeasure μ] {t β : ℝ}
    (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1) (y v : X) :
    let a := Real.exp (-t)
    fderiv ℝ (ell μ (a*β)) y v =
      a * ouMark (retainedLaw μ β) (fun x => fderiv ℝ (ell μ β) x v) t y := by
  intro a
  have ha : 0<a := Real.exp_pos _
  have ha₁ : a<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hEq : (fun z => Real.log (mehlerNormalizer μ β a √(1-a^2) z)) = ell μ (a*β) := by
    funext z
    rw [← actual_lower_gain_likelihood μ ha ha₁ hβ₀ hβ z,Real.log_exp]
  have h := actual_mehler_log_score_direction μ ht hβ y v
  change fderiv ℝ (fun z => Real.log (mehlerNormalizer μ β a √(1-a^2) z)) y v =
    a * ouMark (retainedLaw μ β) (fun x => fderiv ℝ (ell μ β) x v) t y at h
  simpa only [hEq] using h

/-- Exact normalized relative score projection; both gains are normalized
before comparing the canonical lower OU mark. -/
theorem actual_normalized_lower_score_projected (μ : Measure X) [IsProbabilityMeasure μ]
    {t β : ℝ} (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1) (y v : X) :
    let a := Real.exp (-t)
    fderiv ℝ (ell μ (a*β)) y v / (a*β) =
      ouMark (retainedLaw μ β) (fun x => fderiv ℝ (ell μ β) x v / β) t y := by
  intro a
  have ha : a≠0 := (Real.exp_pos _).ne'
  have hd : Continuous (fun x => fderiv ℝ (ell μ β) x v) :=
    ((ell_contDiff μ hβ).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hMark := actual_upper_ou_mark ht μ hβ y _ hd.stronglyMeasurable
  have hMarkDiv := actual_upper_ou_mark ht μ hβ y _ (hd.div_const β).stronglyMeasurable
  rw [actual_lower_score_projected μ ht hβ₀ hβ y v,hMark,hMarkDiv]
  have he (m : ℝ) : a*m/(a*β) = m/β := by field_simp [ha,hβ₀.ne']
  rw [he]
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul,div_eq_mul_inv,mul_assoc]

end
end ColdStartV13.VisitSpareMehlerProjection
