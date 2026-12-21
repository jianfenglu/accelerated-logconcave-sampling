import ColdStartV13.ModerateInitializationEntropy
import ColdStartV13.HeatPosteriorScoreMean
import ColdStartV13.ModerateDecoderMoments
import ColdStartV13.OUEntropy

/-!
# Cold comparison initialization: Fisher, moment, and kinetic contributions

The position-Fisher bound differentiates the actual smooth density;
the current is zero by independence of the initial standard momentum.
-/
namespace ColdStartV13.ModerateInitializationMoments

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.HeatPosteriorScoreMean ColdStartV13.ModerateInitializationEntropy
open ColdStartV13.PosteriorMoments ColdStartV13.ApproxLMCTransfer
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_norm_le_rms {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → E} (h : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ √(∫ x, ‖f x‖^2 ∂μ) := by
  let t := ∫ x, ‖f x‖ ∂μ
  have hn : 0 ≤ t := integral_nonneg (fun _ => norm_nonneg _)
  have hi := h.norm.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hnon (x : E) : 2*t*‖f x‖ ≤ ‖f x‖^2+t^2 := by nlinarith only [sq_nonneg (‖f x‖-t)]
  have hInt := integral_mono (hi.const_mul (2*t)) (hs.add (integrable_const (t^2))) hnon
  change (∫ x, (2*t)*‖f x‖ ∂μ) ≤ ∫ x, ‖f x‖^2+t^2 ∂μ at hInt
  rw [integral_const_mul,integral_add hs (integrable_const (t^2)),integral_const,
    probReal_univ,one_smul] at hInt
  change 2*t*t ≤ _ at hInt
  change t ≤ _
  exact (Real.le_sqrt hn (integral_nonneg fun _ => sq_nonneg _)).2 (by nlinarith only [hInt])

theorem initial_score_bound {F : E → ℝ} (hF : Differentiable ℝ F)
    {a : ℝ≥0} (ha₁ : a ≤ 1) {α : ℝ} (hα : 0 < α)
    (hSC : StrongConvexOn univ α F) (hmode : ∀ x, F 0 ≤ F x)
    (hLip : LipschitzWith a (gradient F)) (x : E) :
    ‖fderiv ℝ (J F) x‖ ≤ (a:ℝ)*(2*‖x‖+√(Module.finrank ℝ E:ℝ)) := by
  let d : ℝ := Module.finrank ℝ E
  have ha : 0 ≤ (a : ℝ) := a.coe_nonneg
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha₁
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hi := gibbs_integrable_of_mode hα hSC hF.continuous 0 hmode
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  have hL := lipschitz_fderiv_of_gradient hLip
  have hdF0 : fderiv ℝ F 0 = 0 := by
    exact ((show IsMinOn F univ (0:E) from fun z _ => hmode z).isLocalMin univ_mem).fderiv_eq_zero
  have hD (z : E) : ‖fderiv ℝ F z‖ ≤ (a:ℝ)*‖z‖ := by
    simpa only [dist_eq_norm,hdF0,sub_zero] using hL.dist_le_mul z 0
  let P := posterior (gibbs F) 1 x
  have hP : P = GaussianConvolution.posterior (gibbs F) 1 x := by
    unfold P posterior GaussianConvolution.posterior
    rw [one_pow]
  obtain ⟨hp,hX⟩ := position_memLp (gibbs F) one_pos x
  rw [← hP] at hp hX
  let : IsProbabilityMeasure P := hp
  have hDx : MemLp (fun z : E => z-x) 2 P := hX.sub (memLp_const x)
  have hG : MemLp (fderiv ℝ F) 2 P := hL.comp_memLp hdF0 hX
  have hFint : Integrable (fun z => fderiv ℝ F z (z-x)) P :=
    (hG.norm.integrable_mul hDx.norm).mono'
      (hL.continuous.clm_apply (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => (fderiv ℝ F z).le_opNorm (z-x))
  let c := ‖fderiv ℝ F x‖
  let S := ∫ z, ‖z-x‖^2 ∂P
  let T := ∫ z, ‖z-x‖ ∂P
  have hT0 : 0 ≤ T := integral_nonneg fun _ => norm_nonneg _
  have hS0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hTS : T ≤ √S := integrable_norm_le_rms hDx
  have hTB : T ≤ √d+c := by
    have hup : -(c*T) ≤ ∫ z, fderiv ℝ F z (z-x) ∂P := by
      have hh := integral_mono ((hDx.norm.integrable (by norm_num)).const_mul (-c)) hFint (fun z => by
        have hm := ProxEllipsoid.strong_gradient_monotone hSC hF x z
        rw [inner_sub_left,inner_gradient_left,inner_gradient_left] at hm
        have hnorm := (fderiv ℝ F x).le_opNorm (z-x)
        rw [Real.norm_eq_abs] at hnorm
        have hl := (neg_le_abs (fderiv ℝ F x (z-x))).trans hnorm
        change (-c)*‖z-x‖ ≤ fderiv ℝ F z (z-x)
        nlinarith only [hm,hl,mul_nonneg hα.le (sq_nonneg ‖z-x‖)])
      rw [integral_const_mul] at hh
      change (-c)*T ≤ _ at hh
      linarith only [hh]
    have hS := posterior_radial_stein hF hL hi (t:=1) one_pos x
    change (1:ℝ)⁻¹*S + (∫ z, fderiv ℝ F z (z-x) ∂P) = d at hS
    simp only [inv_one,one_mul] at hS
    have hSup : S ≤ d+c*√S := by
      have hcT := mul_le_mul_of_nonneg_left hTS (norm_nonneg (fderiv ℝ F x))
      change c*T ≤ c*√S at hcT
      linarith only [hS,hup,hcT]
    apply hTS.trans
    by_contra! contra
    have hdR := Real.sq_sqrt hd0
    have hSR := Real.sq_sqrt hS0
    have hc0 : 0 ≤ c := norm_nonneg _
    have hh := mul_pos (sub_pos.mpr contra) (show 0 < √S+√d from by linarith only [contra,hc0,Real.sqrt_nonneg d])
    nlinarith only [hh,hdR,hSR,hSup,mul_nonneg hc0 (Real.sqrt_nonneg d)]
  have hXi : Integrable (fun z : E => ‖z‖) P := hX.norm.integrable (by norm_num)
  have hIbound : (∫ z : E, ‖z‖ ∂P) ≤ 2*‖x‖+√d := by
    have hp := integral_mono hXi ((hDx.norm.integrable (by norm_num)).add (integrable_const ‖x‖))
      (fun z => norm_le_norm_sub_add z x)
    change (∫ z, ‖z‖ ∂P) ≤ ∫ z, ‖z-x‖+‖x‖ ∂P at hp
    rw [integral_add (hDx.norm.integrable (by norm_num)) (integrable_const ‖x‖),
      integral_const,probReal_univ,one_smul] at hp
    change _ ≤ T+‖x‖ at hp
    have hc : c ≤ ‖x‖ := (hD x).trans (mul_le_of_le_one_left (norm_nonneg _) ha1)
    linarith only [hp,hTB,hc]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he := gaussian_logScore_eq_posterior_mean hF hL hi (t:=1) one_pos x v
  rw [integral_neg] at he
  have he' : fderiv ℝ (J F) x v = ∫ z, fderiv ℝ F z v ∂P := by
    let f := fun y => Real.log (density (gibbs F) 1 y)
    change fderiv ℝ (-f) x v = _
    change fderiv ℝ f x v = -(∫ z, fderiv ℝ F z v ∂P) at he
    rw [fderiv_neg,neg_apply,he,neg_neg]
  rw [he']
  have hv := hG.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)
  calc
    _ ≤ ∫ z, ‖fderiv ℝ F z v‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ((a:ℝ)*‖v‖)*‖z‖ ∂P := integral_mono
      (hv.norm.integrable (by norm_num)) (hXi.const_mul _) (fun z => by
        exact ((fderiv ℝ F z).le_opNorm v).trans
          ((mul_le_mul_of_nonneg_right (hD z) (norm_nonneg _)).trans_eq (by ring)))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hIbound (by positivity)).trans_eq (by ring)

def positionRelativeScore (F : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (J F) x-innerSL ℝ x

theorem initial_fisher {F : E → ℝ} (hF : Differentiable ℝ F)
    {a : ℝ≥0} (ha₁ : a ≤ 1) {α : ℝ} (hα : 0 < α)
    (hSC : StrongConvexOn univ α F) (hmode : ∀ x, F 0 ≤ F x)
    (hLip : LipschitzWith a (gradient F)) :
    Integrable (fun x : E => ‖positionRelativeScore F x‖^2) (stdGaussian E) ∧
      (∫ w : E × E, ‖positionRelativeScore F w.1‖^2 ∂law E) ≤
      20*(Module.finrank ℝ E:ℝ) := by
  let D : ℝ := Module.finrank ℝ E
  have hd0 : 0 ≤ D := by dsimp [D]; positivity
  have hi := gibbs_integrable_of_mode hα hSC hF.continuous 0 hmode
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  obtain ⟨hc,hp⟩ := gaussian_density_contDiff_pos (gibbs F) (v:=1) one_pos
  have hJ : ContDiff ℝ 2 (J F) := (hc.log (fun x => (hp x).ne')).neg
  have hB (x : E) : ‖positionRelativeScore F x‖^2 ≤ 18*‖x‖^2+2*D := by
    unfold positionRelativeScore
    have h := initial_score_bound hF ha₁ hα hSC hmode hLip x
    change ‖fderiv ℝ (J F) x‖ ≤ (a:ℝ)*(2*‖x‖+√D) at h
    have ha1 : (a:ℝ) ≤ 1 := by exact_mod_cast ha₁
    have h' := h.trans (mul_le_of_le_one_left (by positivity) ha1)
    have hn : ‖fderiv ℝ (J F) x-innerSL ℝ x‖ ≤ 3*‖x‖+√D := by
      have e : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
        intro v
        rw [innerSL_apply_apply]
        exact norm_inner_le_norm x v
      have h₁ := norm_sub_le (fderiv ℝ (J F) x) (innerSL ℝ x)
      linarith only [h',h₁,e]
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    nlinarith only [sq_nonneg (3*‖x‖-√D),Real.sq_sqrt hd0]
  obtain ⟨hg,hg'⟩ := stdGaussian_squared_norm (E:=E)
  have hi' : Integrable (fun x : E => 18*‖x‖^2+2*D) (stdGaussian E) :=
    (hg.const_mul 18).add (integrable_const _)
  have hC : Continuous (positionRelativeScore F) :=
    (hJ.continuous_fderiv (by norm_num)).sub (innerSL ℝ).continuous
  have hInt : Integrable (fun x : E => ‖positionRelativeScore F x‖^2) (stdGaussian E) := hi'.mono' (hC.norm.pow 2).aestronglyMeasurable <| Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB x
  refine ⟨hInt,?_⟩
  have h' := integral_mono hInt hi' hB
  rw [integral_add (hg.const_mul 18) (integrable_const (2*D)),integral_const_mul,
    hg',integral_const,probReal_univ,one_smul] at h'
  rw [law,integral_fun_fst (fun x : E => ‖positionRelativeScore F x‖^2),probReal_univ,one_smul]
  change _ ≤ 20*D
  linarith only [h']

omit [CompleteSpace E] in
theorem initial_second_moment :
    Integrable (fun w : E × E => ‖w.1‖^2+‖w.2‖^2) (law E) ∧
    (∫ w : E×E, (‖w.1‖^2+‖w.2‖^2) ∂(law E)) = 2*(Module.finrank ℝ E:ℝ) := by
  obtain ⟨h,h'⟩ := stdGaussian_squared_norm (E:=E)
  have h₁ := h.comp_fst (stdGaussian E)
  have h₂ := h.comp_snd (stdGaussian E)
  refine ⟨h₁.add h₂,?_⟩
  rw [law,integral_add h₁ h₂,integral_fun_fst (fun x : E => ‖x‖^2),
    integral_fun_snd (fun x : E => ‖x‖^2),h',probReal_univ,one_smul,← two_mul]

theorem initial_current_zero {Y : Type*} [MeasurableSpace Y] (p : Measure Y)
    [IsProbabilityMeasure p] (displacement : Y → E)
    (hI : Integrable (fun w : Y × E => inner ℝ (displacement w.1) w.2)
      (p.prod (stdGaussian E))) :
    ∫ w : Y × E, inner ℝ (displacement w.1) w.2 ∂(p.prod (stdGaussian E)) = 0 := by
  rw [integral_prod _ hI]
  have hi : Integrable (id : E → E) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ:=stdGaussian E)).integrable (by norm_num)
  have h (x : Y) : (∫ y : E, inner ℝ (displacement x) y ∂stdGaussian E) = 0 := by
    have hh := integral_inner (𝕜:=ℝ) hi (displacement x)
    change (∫ y : E, inner ℝ (displacement x) y ∂stdGaussian E) = _ at hh
    rw [hh]
    change inner ℝ (displacement x) (∫ y : E, y ∂stdGaussian E) = 0
    rw [integral_id_stdGaussian,inner_zero_right]
  simp only [h,integral_zero]

omit [CompleteSpace E] in
/-- State and independent noisy position still have a product law with
the untouched standard Gaussian momentum. -/
theorem initial_current_observation (v : ℝ) :
    let γ := stdGaussian E
    ((γ.prod γ).prod γ).map
      (fun w : (E × E) × E => (w.1.1+√v • w.1.2,w.2)) =
      (ColdStartV13.HeatTail.heatLaw γ v).prod γ := by
  intro γ
  change ((γ.prod γ).prod γ).map (Prod.map (fun x : E × E => x.1+√v • x.2) id) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,Measure.map_id]
  rfl

omit [CompleteSpace E] in
/-- At each initial OU precision the joint law of position and observed
momentum is still the independent product law. Thus the initial relative
momentum score need not be estimated; its posterior pairing is zero. -/
theorem initial_momentum_OU_invariant {t : ℝ} (ht : 0 ≤ t) :
    let γ := stdGaussian E
    (γ.prod (γ.prod γ)).map (Prod.map id (ColdStartV13.OUMarkov.ouStep t)) = law E := by
  intro γ
  have hh : Measurable (ColdStartV13.OUMarkov.ouStep (H:=E) t) := by
    unfold ColdStartV13.OUMarkov.ouStep
    fun_prop
  rw [← Measure.map_prod_map _ _ measurable_id hh,Measure.map_id]
  change γ.prod (ColdStartV13.OUEntropy.ouLaw γ t) = _
  rw [ColdStartV13.OUEntropy.ouLaw_stdGaussian ht]
  rfl

omit [CompleteSpace E] in
/-- Smooth product log-ratio representative independent of momentum. -/
theorem initial_momentum_score_zero (F : E → ℝ) (x p : E) :
    fderiv ℝ (fun _ : E => J F x-ExactLMCMixing.quadratic 1 x) p = 0 :=
  by
    change fderiv ℝ (Function.const E (J F x-ExactLMCMixing.quadratic 1 x)) p = 0
    exact congr_fun (fderiv_const (𝕜:=ℝ) (E:=E) (J F x-ExactLMCMixing.quadratic 1 x)) p


end
end ColdStartV13.ModerateInitializationMoments
