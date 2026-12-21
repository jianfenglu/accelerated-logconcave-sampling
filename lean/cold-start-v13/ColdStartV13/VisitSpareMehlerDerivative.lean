
import ColdStartV13.VisitSpareMehlerMark
import ColdStartV13.RetainedWarmScore
import ColdStartV13.WarmFibreTail

/-! Genuine differentiation of the source Mehler likelihood. Gaussian
subunit volatility leaves a strict exponential margin, absorbing the
actual retained likelihood's linear score growth. No moments of the
unsmoothed latent prior are assumed. -/
namespace ColdStartV13.VisitSpareMehlerDerivative
open Set Filter MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.ExactLMCMixing ColdStartV13.GibbsCurvature
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.RetainedWarmScore
open ColdStartV13.WarmFibreTail ColdStartV13.VisitSpareMehlerMark ColdStartV13.OUIntegratedMark
open scoped ENNReal Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "Γ" => (stdGaussian E)

theorem gaussian_exp_below_half (b : ℝ) (hb : b<1/2) :
    Integrable (fun w : E => Real.exp (b*‖w‖^2)) Γ := by
  rw [gaussian_eq_gibbs_quadratic,GibbsCurvature.gibbs]
  refine (integrable_tilted_iff (quadratic_integrable (E:=E) one_pos) _).2 ?_
  refine (quadratic_integrable (E:=E) (m:=1-2*b) (by linarith)).congr (ae_of_all _ fun w => ?_)
  change Real.exp (-quadratic (1-2*b) w) = Real.exp (-quadratic 1 w) • Real.exp (b*‖w‖^2)
  rw [smul_eq_mul,← Real.exp_add]
  congr 1
  unfold quadratic
  ring

theorem linear_absorb_exp_square (ε n : ℝ) (hε : 0<ε) (_hN : 0≤n) :
    1+n≤(2+ε⁻¹)*Real.exp (ε*n^2) := by
  have hi : 0≤ε⁻¹ := inv_nonneg.mpr hε.le
  have h := Real.add_one_le_exp (ε*n^2)
  have hmul := mul_le_mul_of_nonneg_left h (show 0≤2+ε⁻¹ by positivity)
  have he : (2+ε⁻¹)*(ε*n^2+1) = 2*ε*n^2+n^2+2+ε⁻¹ := by
    field_simp [hε.ne']
    ring
  rw [he] at hmul
  nlinarith only [hmul,hi,sq_nonneg (n-1),mul_nonneg hε.le (sq_nonneg n)]

def mehlerRead (g σ : ℝ) (y w : E) : E := g • y+σ • w

def mehlerWeight (μ : Measure E) (β g σ : ℝ) (y w : E) : ℝ :=
  Real.exp (ell μ β (mehlerRead g σ y w))

def mehlerNormalizer (μ : Measure E) (β g σ : ℝ) (y : E) : ℝ :=
  ∫ w, mehlerWeight μ β g σ y w ∂Γ

def mehlerSlope (μ : Measure E) (β g σ : ℝ) (y w : E) : E→L[ℝ]ℝ :=
  (g*mehlerWeight μ β g σ y w) • fderiv ℝ (ell μ β) (mehlerRead g σ y w)

theorem mehler_weight_hasFDerivAt (μ : Measure E) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) (g σ : ℝ) (y w : E) :
    HasFDerivAt (fun z => mehlerWeight μ β g σ z w) (mehlerSlope μ β g σ y w) y := by
  have hR : HasFDerivAt (fun z : E => mehlerRead g σ z w) (g • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).const_smul g).add_const _
  have h := (((ell_contDiff μ hβ).differentiable (by norm_num)
    (mehlerRead g σ y w)).hasFDerivAt.comp y hR).exp
  refine h.congr_fderiv ?_
  ext z
  simp only [mehlerSlope,mehlerWeight,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,Function.comp_apply]
  ring

set_option maxHeartbeats 1600000 in
theorem mehler_integrable_dominated (μ : Measure E) [IsProbabilityMeasure μ]
    {β g σ : ℝ} (hβ : β^2<1) (hg : 0≤g) (hg₁ : g≤1)
    (hσ : σ^2<1) (y : E) :
    ∃ B : E→ℝ, Integrable B Γ ∧ ∀ z ∈ Metric.ball y 1, ∀ w,
      mehlerWeight μ β g σ z w ≤ B w ∧ ‖mehlerSlope μ β g σ z w‖≤B w := by
  let τ := (1-σ^2)/4
  let b := (σ^2+τ)/2
  let R := 1+‖y‖
  obtain ⟨K,hK,hK'⟩ := ell_derivative_growth μ hβ
  let A := Real.log (HeatEquation.prefactor E (1-β^2))-Real.log (HeatEquation.prefactor E 1)
  let N := A+(R^2+R^2*σ^2/τ)/2
  let C := Real.exp N * (1+g*K*(1+R+|σ|)*(2+τ⁻¹))
  let B := fun w : E => C*Real.exp ((b+τ)*‖w‖^2)
  have hτ : 0<τ := by unfold τ; linarith
  have hR : 0≤R := by unfold R; positivity
  have hB : b+τ<1/2 := by unfold b τ; linarith
  have hC : 0≤C := by unfold C; positivity
  refine ⟨B,(gaussian_exp_below_half (E:=E) (b+τ) hB).const_mul C,?_⟩
  intro z hz w
  have hZY : ‖z-y‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hzR : ‖z‖≤R := by
    have h := norm_add_le (z-y) y
    rw [sub_add_cancel] at h
    unfold R
    linarith
  have hgR : ‖g • z‖≤R := by
    rw [norm_smul,Real.norm_of_nonneg hg]
    exact (mul_le_of_le_one_left (norm_nonneg z) hg₁).trans hzR
  have hSq : ‖mehlerRead g σ z w‖^2 ≤ R^2+R^2*σ^2/τ+(σ^2+τ)*‖w‖^2 := by
    unfold mehlerRead
    refine (affine_sq_bound (g • z) σ hτ w).trans ?_
    gcongr
  have hEll := ell_upper μ hβ (mehlerRead g σ z w)
  have hArg : ell μ β (mehlerRead g σ z w) ≤ N+b*‖w‖^2 := by
    unfold N A b
    linarith only [hEll,hSq]
  have hW : mehlerWeight μ β g σ z w≤Real.exp N * Real.exp (b*‖w‖^2) := by
    rw [mehlerWeight,← Real.exp_add]
    exact Real.exp_le_exp.mpr hArg
  have hRead : ‖mehlerRead g σ z w‖ ≤ R+|σ| * ‖w‖ := by
    unfold mehlerRead
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul σ w,Real.norm_eq_abs]
    exact add_le_add hgR le_rfl
  have hLin : 1+‖mehlerRead g σ z w‖ ≤ (1+R+|σ|)*(1+‖w‖) := by
    nlinarith only [hRead, hR, norm_nonneg w, abs_nonneg σ, mul_nonneg hR (norm_nonneg w)]
  have hAbs := linear_absorb_exp_square τ ‖w‖ hτ (norm_nonneg _)
  have hUpper : Real.exp (b*‖w‖^2)≤Real.exp ((b+τ)*‖w‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hτ.le) (sq_nonneg _))
  have hNC : Real.exp N≤C := by
    unfold C
    exact le_mul_of_one_le_right (Real.exp_nonneg _) (le_add_of_nonneg_right (by positivity))
  refine ⟨hW.trans (mul_le_mul hNC hUpper (Real.exp_nonneg _) hC),?_⟩
  have hW₀ : 0≤mehlerWeight μ β g σ z w := Real.exp_nonneg _
  rw [mehlerSlope,norm_smul,Real.norm_of_nonneg (mul_nonneg hg hW₀)]
  calc
    _ ≤ (g*(Real.exp N*Real.exp (b*‖w‖^2)))*(K*((1+R+|σ|)*(1+‖w‖))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hW hg)
        ((hK' _).trans (mul_le_mul_of_nonneg_left hLin hK.le)) (norm_nonneg _) (by positivity)
    _ ≤ (g*(Real.exp N*Real.exp (b*‖w‖^2)))*
        (K*((1+R+|σ|)*((2+τ⁻¹)*Real.exp (τ*‖w‖^2)))) := by gcongr
    _ = (Real.exp N*(g*K*(1+R+|σ|)*(2+τ⁻¹)))*Real.exp ((b+τ)*‖w‖^2) := by
      rw [show (b+τ)*‖w‖^2=b*‖w‖^2+τ*‖w‖^2 by ring, Real.exp_add (b*‖w‖^2) (τ*‖w‖^2)]
      ring
    _ ≤ B w := by
      unfold B C
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)) (Real.exp_nonneg _))
        (Real.exp_nonneg _)

theorem mehler_normalizer_hasFDerivAt (μ : Measure E) [IsProbabilityMeasure μ]
    {β g σ : ℝ} (hβ : β^2<1) (hg : 0≤g) (hg₁ : g≤1)
    (hσ : σ^2<1) (y : E) :
    Integrable (mehlerWeight μ β g σ y) Γ ∧
      Integrable (mehlerSlope μ β g σ y) Γ ∧
      HasFDerivAt (mehlerNormalizer μ β g σ) (∫ w,mehlerSlope μ β g σ y w ∂Γ) y := by
  obtain ⟨B,hB,hDom⟩ := mehler_integrable_dominated μ hβ hg hg₁ hσ y
  have hM (z : E) : AEStronglyMeasurable (mehlerWeight μ β g σ z) Γ := by
    unfold mehlerWeight
    exact (ell_contDiff μ hβ).continuous.measurable.exp.comp (by unfold mehlerRead; fun_prop)
      |>.aestronglyMeasurable
  have hD : AEStronglyMeasurable (mehlerSlope μ β g σ y) Γ := by
    unfold mehlerSlope mehlerWeight
    have hRead : Continuous (mehlerRead g σ y) := by unfold mehlerRead; fun_prop
    have he := (ell_contDiff μ hβ).continuous.comp hRead
    have hd := ((ell_contDiff μ hβ).continuous_fderiv (by norm_num)).comp hRead
    exact (((Real.continuous_exp.comp he).const_mul g).smul hd).aestronglyMeasurable
  have hY := hDom y (Metric.mem_ball_self (by norm_num))
  have hI := hB.mono' (hM y) (ae_of_all _ fun w => by
    change ‖Real.exp (ell μ β (mehlerRead g σ y w))‖ ≤ B w
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (hY w).1)
  have hSlope := hB.mono' hD (ae_of_all _ fun w => (hY w).2)
  refine ⟨hI,hSlope,?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall hM) hI hD
    (ae_of_all _ fun w z hz => (hDom z hz w).2) hB
    (ae_of_all _ fun w z _ => mehler_weight_hasFDerivAt μ hβ g σ z w)

theorem actual_mehler_log_score_direction (μ : Measure E) [IsProbabilityMeasure μ]
    {t β : ℝ} (ht : 0<t) (hβ : β^2<1) (y v : E) :
    let g := Real.exp (-t)
    let σ := √(1-g^2)
    fderiv ℝ (fun z => Real.log (mehlerNormalizer μ β g σ z)) y v =
      g*ouMark (retainedLaw μ β) (fun u => fderiv ℝ (ell μ β) u v) t y := by
  intro g σ
  have hg : 0<g := Real.exp_pos _
  have hg₁ : g<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs : σ^2=1-g^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁.le)])
  have hσ : σ^2<1 := by rw [hs]; nlinarith [sq_pos_of_pos hg]
  obtain ⟨hI,hSI,hF⟩ := mehler_normalizer_hasFDerivAt μ hβ hg.le hg₁.le hσ y
  let N := mehlerNormalizer μ β g σ y
  have hN : 0<N := integral_exp_pos hI
  have hDm := (hF.log hN.ne').fderiv
  rw [hDm,smul_apply,smul_eq_mul]
  have hApply := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hSI
  change (∫ w,mehlerSlope μ β g σ y w v ∂Γ) =
    (∫ w,mehlerSlope μ β g σ y w ∂Γ) v at hApply
  rw [← hApply]
  have hM : StronglyMeasurable (fun u => fderiv ℝ (ell μ β) u v) :=
    (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp
      (measurable_fderiv ℝ (ell μ β))).stronglyMeasurable
  have hMark := actual_upper_ou_mark ht μ hβ y (fun u => fderiv ℝ (ell μ β) u v) hM
  change ouMark (retainedLaw μ β) (fun u => fderiv ℝ (ell μ β) u v) t y =
    ∫ w, (mehlerWeight μ β g σ y w/N)*fderiv ℝ (ell μ β) (mehlerRead g σ y w) v ∂Γ at hMark
  rw [hMark]
  change N⁻¹ * (∫ w,mehlerSlope μ β g σ y w v ∂Γ) =
    g * (∫ w, (mehlerWeight μ β g σ y w/N)*fderiv ℝ (ell μ β) (mehlerRead g σ y w) v ∂Γ)
  simp only [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [mehlerSlope,smul_apply,smul_eq_mul]
  ring

end
end ColdStartV13.VisitSpareMehlerDerivative

#print axioms ColdStartV13.VisitSpareMehlerDerivative.gaussian_exp_below_half
#print axioms ColdStartV13.VisitSpareMehlerDerivative.linear_absorb_exp_square
#print axioms ColdStartV13.VisitSpareMehlerDerivative.mehler_weight_hasFDerivAt
#print axioms ColdStartV13.VisitSpareMehlerDerivative.mehler_integrable_dominated
#print axioms ColdStartV13.VisitSpareMehlerDerivative.mehler_normalizer_hasFDerivAt
#print axioms ColdStartV13.VisitSpareMehlerDerivative.actual_mehler_log_score_direction
