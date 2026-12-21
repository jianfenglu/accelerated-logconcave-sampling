import ColdStartV13.ApproxLMCTransfer
import ColdStartV13.HeatPosteriorUpper

/-!
# Fallback exact LMC: Gaussian warm start and step interpolation

The analytic route is Vempala–Wibisono, as stated in Chewi,
*Log-Concave Sampling*, Theorem 4.2.7. We use the actual finite
kernel from `ApproxLMCTransfer` and the actual Moreau Gibbs law,
with no modification to the curvature, initialization, or schedule.
-/

namespace ColdStartV13.ExactLMCMixing

open MeasureTheory InformationTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.GibbsCurvature
open ColdStartV13.ApproxLMCTransfer
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def quadratic (m : ℝ) (x : E) : ℝ := m/2*‖x‖^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_strongConvex (m : ℝ) : StrongConvexOn univ m (quadratic (E:=E) m) := by
  rw [strongConvexOn_iff_convex, show (fun x : E => quadratic m x-m/2*‖x‖^2) = fun _ => 0 by
    funext x; simp [quadratic]]
  exact convexOn_const _ convex_univ

theorem quadratic_integrable {m : ℝ} (hm : 0 < m) :
    Integrable (fun x : E => Real.exp (-quadratic m x)) (volume : Measure E) :=
  gibbs_integrable_of_mode hm (quadratic_strongConvex m) (by unfold quadratic; fun_prop) 0
    (fun x => by simp only [quadratic, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]; positivity)

theorem quadratic_normalizer {m : ℝ} (hm : 0 < m) :
    gaussPrefactor E m⁻¹ * partition (quadratic (E:=E) m) = 1 := by
  let γ := (stdGaussian E).map (fun z : E => Real.sqrt m⁻¹ • z)
  have hγ : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have he := map_sqrt_smul_stdGaussian_eq_withDensity (E:=E) m⁻¹ (inv_pos.mpr hm)
  change γ = volume.withDensity _ at he
  have he' : γ = (volume : Measure E).withDensity (fun x =>
      ENNReal.ofReal (gaussPrefactor E m⁻¹ * Real.exp (-quadratic m x))) := by
    rw [he]
    congr 1
    funext x
    unfold gaussPrefactor quadratic
    have heq : -‖x‖^2/(2*m⁻¹) = -(m/2*‖x‖^2) := by field_simp
    rw [heq]
  have hu := measure_univ (μ:=γ)
  rw [he', withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hu
  rw [← ofReal_integral_eq_lintegral_ofReal ((quadratic_integrable (E:=E) hm).const_mul _)
    (Eventually.of_forall fun _ => mul_nonneg (gaussPrefactor_pos (E:=E) (inv_pos.mpr hm)).le
      (Real.exp_nonneg _)), integral_const_mul] at hu
  have hmass : 0 ≤ gaussPrefactor E m⁻¹ * partition (quadratic (E:=E) m) :=
    mul_nonneg (gaussPrefactor_pos (E:=E) (inv_pos.mpr hm)).le
      (integral_nonneg fun _ => Real.exp_nonneg _)
  exact (ENNReal.ofReal_eq_ofReal_iff hmass zero_le_one).mp (by simpa only [ENNReal.ofReal_one, partition] using hu)

theorem quadratic_partition {m : ℝ} (hm : 0 < m) :
    partition (quadratic (E:=E) m) = (Real.sqrt (2*Real.pi*m⁻¹))^Module.finrank ℝ E := by
  have hn := quadratic_normalizer (E:=E) hm
  have hp := gaussPrefactor_pos (E:=E) (inv_pos.mpr hm)
  have h := (eq_div_iff hp.ne').2 (by linarith only [hn] :
    partition (quadratic (E:=E) m) * gaussPrefactor E m⁻¹ = 1)
  rw [h]
  simp only [one_div, gaussPrefactor, inv_pow, inv_inv]

theorem gaussian_eq_gibbs_quadratic : stdGaussian E = gibbs (quadratic (E:=E) 1) := by
  have hγ := map_sqrt_smul_stdGaussian_eq_withDensity (E:=E) 1 (by norm_num)
  simp only [Real.sqrt_one, one_smul, Measure.map_id'] at hγ
  rw [hγ, gibbs, Measure.tilted]
  congr 1
  funext x
  rw [show (∫ y : E, Real.exp (-quadratic 1 y)) = _ from quadratic_partition (E:=E) one_pos]
  have he : -‖x‖^2/(2*1) = -quadratic 1 x := by unfold quadratic; ring
  rw [he, (((show (1:ℝ)⁻¹ = 1 by simp))) , inv_pow, div_eq_mul_inv, mul_comm]

/-- Actual standard Gaussian initial relative entropy upper bound. The
quadratic sandwich is obtained below for the unit Moreau envelope. -/
theorem gaussianWarmKL {W : E → ℝ} (hW : Continuous W) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ x, quadratic m x ≤ W x) (hhi : ∀ x, W x ≤ quadratic 1 x) :
    klDiv (stdGaussian E) (gibbs W) ≤ ENNReal.ofReal
      (((Module.finrank ℝ E : ℝ)/2)*Real.log (m⁻¹)) := by
  let Q := quadratic (E:=E) 1
  have hQ : Continuous Q := by unfold Q quadratic; fun_prop
  have hZQ := quadratic_integrable (E:=E) one_pos
  have hZW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E) := by
    refine (quadratic_integrable (E:=E) hm).mono' hW.neg.rexp.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg (hlo x))
  have hprob := gibbs_probability hZW
  have hPQ : IsProbabilityMeasure (gibbs Q) := gibbs_probability hZQ
  have hlogs := HeatPosteriorUpper.gibbsLogRatio_ae Q W hQ hZQ hZW
  have hWnonneg (x : E) : 0 ≤ W x := (show 0 ≤ quadratic m x by unfold quadratic; positivity).trans (hlo x)
  have hQI : Integrable Q (stdGaussian E) :=
    (stdGaussian_squared_norm (E:=E)).1.const_mul (1/2)
  have hQI' : Integrable Q (gibbs Q) := gaussian_eq_gibbs_quadratic (E:=E) ▸ hQI
  have hWI : Integrable W (gibbs Q) := hQI'.mono' hW.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hWnonneg x)]; exact hhi x)
  let C := Real.log (partition W)-Real.log (partition Q)
  have hℓI : Integrable (HeatPosteriorUpper.gibbsLogRatio Q W) (gibbs Q) :=
    ((hWI.sub hQI').add (integrable_const C))
  have hac : gibbs Q ≪ gibbs W := (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hZW)
  have hint : (∫ x, llr (gibbs Q) (gibbs W) x ∂gibbs Q) ≤ C := by
    rw [integral_congr_ae hlogs]
    refine (integral_mono hℓI (integrable_const C) (fun x => ?_)).trans_eq ?_
    · change W x-Q x+C ≤ C
      linarith only [hhi x]
    · simp
  have hZle : partition W ≤ partition (quadratic (E:=E) m) :=
    integral_mono hZW (quadratic_integrable hm) (fun x => Real.exp_le_exp.mpr (neg_le_neg (hlo x)))
  have hlogC : C ≤ (Module.finrank ℝ E : ℝ)/2*Real.log (m⁻¹) := by
    have hl := Real.strictMonoOn_log.monotoneOn (show partition W ∈ Ioi (0:ℝ) from partition_pos hW hZW)
      (show partition (quadratic (E:=E) m) ∈ Ioi (0:ℝ) from (partition_pos (by unfold quadratic; fun_prop)
        (quadratic_integrable hm))) hZle
    calc
      C ≤ Real.log (partition (quadratic (E:=E) m))-Real.log (partition Q) :=
        sub_le_sub_right hl _
      _ = _ := by
        rw [quadratic_partition hm, show Q = quadratic (E:=E) 1 from rfl,
          quadratic_partition one_pos, Real.log_pow, Real.log_pow, Real.log_sqrt (by positivity),
          Real.log_sqrt (by positivity), Real.log_mul (by positivity : 2*Real.pi ≠ 0) (inv_ne_zero hm.ne')]
        simp only [inv_one, mul_one]
        ring
  rw [gaussian_eq_gibbs_quadratic, klDiv_of_ac_of_integrable hac (hℓI.congr hlogs.symm)]
  simpa only [probReal_univ, add_sub_cancel_right] using ENNReal.ofReal_le_ofReal (hint.trans hlogC)

open ConvexAnalysis

/-- Genuine initial KL estimate for the rounded unit Moreau envelope,
including the exact curvature coefficient and a zero-centered mode. -/
theorem moreau_gaussianWarmKL {V : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hV : StrongConvexOn univ s V) (hc : Continuous V) (h0 : V 0 = 0) (hn : ∀ x, 0 ≤ V x) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    klDiv (stdGaussian E) (gibbs W) ≤ ENNReal.ofReal
      (((Module.finrank ℝ E : ℝ)/2)*Real.log (1+1/s)) := by
  intro W
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F := fun x => (V x : EReal)
  let m := 1/(1+1/s)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hVcv := strongConvexOn_zero.mp (hV.mono hs.le)
  have hF : ConvexFun F := convexFun_coe_iff.mpr hVcv
  have hFl : LowerSemicontinuous F := (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hFp : IsProper F := ⟨fun _ => EReal.bot_lt_coe _, ⟨0,EReal.coe_lt_top _⟩⟩
  have hWD : Differentiable ℝ W := fun x => (MoreauFallback.unit_moreau_finite V hVcv hc x).differentiableAt
  have hWstr : StrongConvexOn univ m W := MoreauFallback.unit_moreau_fallback_curvature V hV hc hs
  have hWeq (x : E) : W x = V (prox F x) + ‖prox F x-x‖^2/2 := by
    simpa [W, F] using hF.toReal_moreauEnvelope hFl hFp (by norm_num : (0:ℝ) < 1) x
  have hp0 : prox F 0 = 0 := by
    have hp := MoreauFallback.unit_prox_minimizes V hVcv hc (0:E) (0:E)
    have hpq : ‖prox F 0‖^2 ≤ 0 := by
      change V (prox F 0) + ‖prox F 0-(0:E)‖^2/2 ≤ V 0 + ‖(0:E)-0‖^2/2 at hp
      simp only [sub_zero, h0, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, add_zero] at hp
      linarith only [hp, hn (prox F 0)]
    exact norm_eq_zero.mp (by nlinarith only [hpq, sq_nonneg ‖prox F 0‖])
  have hW0 : W 0 = 0 := by rw [hWeq, hp0]; simp [h0]
  have hG0 : HasGradientAt W 0 0 := by
    simpa only [F, hp0, sub_zero] using MoreauFallback.unit_moreau_finite V hVcv hc (0:E)
  have hF0 : fderiv ℝ W 0 = 0 := by
    rw [hG0.hasFDerivAt.fderiv]
    simp
  have hlo (x : E) : quadratic m x ≤ W x := by
    have ht := ProxEllipsoid.strong_tangent hWstr hWD (0:E) x
    simpa [hW0,hF0,quadratic] using ht
  have hhi (x : E) : W x ≤ quadratic 1 x := by
    rw [hWeq]
    have h := MoreauFallback.unit_prox_minimizes V hVcv hc x (0:E)
    simpa [h0,sub_zero,zero_sub,norm_neg,quadratic,div_eq_mul_inv,mul_comm] using h
  simpa [m] using gaussianWarmKL hWD.continuous hm hlo hhi

section GaussianInterpolation

variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- Within one Euler step, `t` is elapsed physical time and the first
coordinate is kept to retain the same frozen gradient. -/
abbrev interpolationJoint (g : E → E) (t : ℝ) (μ : Measure E) : Measure (E × E) :=
  gaussianJoint μ (eulerMean g t) (2*t)

abbrev interpolationLaw (g : E → E) (t : ℝ) (μ : Measure E) : Measure E :=
  lmcStep g t ∘ₘ μ

omit [IsProbabilityMeasure μ] in
theorem interpolationLaw_zero (g : E → E) (hg : Measurable g) :
    interpolationLaw g 0 μ = μ := by
  have he : Measurable (eulerMean g (0:ℝ)) := by unfold eulerMean; fun_prop
  have hκ : lmcStep g 0 = Kernel.id := by
    ext x s hs
    rw [gaussianStep_apply _ he]
    simp [eulerMean, Kernel.id_apply, Measure.map_const]
  change lmcStep g 0 ∘ₘ μ = μ
  rw [hκ, Measure.id_comp]

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem interpolationLaw_at_grid (g : E → E) (h : ℝ) (n : ℕ) :
    interpolationLaw g h (lmcLaw g h n) = lmcLaw g h (n+1) := rfl

/-- Exact finite-dimensional interpolation increment law. -/
theorem interpolation_displacement_law (g : E → E) (hg : Measurable g) (t : ℝ) :
    (interpolationJoint g t μ).map (fun z => z.2-z.1) =
      gaussianStep (fun x => -t • g x) (2*t) ∘ₘ μ := by
  let a := fun x => -t • g x
  let T := fun z : E × E => (z.1,eulerMean g t z.1+Real.sqrt (2*t) • z.2)
  let F := fun z : E × E => a z.1+Real.sqrt (2*t) • z.2
  have ha : Measurable a := by unfold a; fun_prop
  have ht : Measurable T := by unfold T eulerMean; fun_prop
  have hf : Measurable F := by unfold F; fun_prop
  have he : (fun z : E × E => z.2-z.1) ∘ T = F := by
    funext z
    simp only [Function.comp_apply, T, F, a, eulerMean]
    module
  have hstep := gaussianJoint_eq_compProd μ a ha (2*t)
  have hmap := congrArg (fun p : Measure (E × E) => Measure.map Prod.snd p) hstep
  have hjoint : gaussianJoint μ a (2*t) =
      (μ.prod (stdGaussian E)).map (fun z : E × E => (z.1,F z)) := rfl
  rw [hjoint, Measure.map_map measurable_snd (measurable_fst.prodMk hf)] at hmap
  change (μ.prod (stdGaussian E)).map F = (μ ⊗ₘ gaussianStep a (2*t)).snd at hmap
  have hκ := gaussianStep_markov a ha (2*t)
  rw [Measure.snd_compProd] at hmap
  change ((μ.prod (stdGaussian E)).map T).map (fun z => z.2-z.1) = _
  rw [Measure.map_map (by fun_prop) ht,he]
  exact hmap

theorem interpolation_displacement_moment (g : E → E) (hg : Measurable g)
    {t : ℝ} (ht : 0 ≤ t) (hG : Integrable (fun x => ‖g x‖^2) μ) :
    Integrable (fun z => ‖z.2-z.1‖^2) (interpolationJoint g t μ) ∧
    (∫ z, ‖z.2-z.1‖^2 ∂interpolationJoint g t μ) =
      t^2*(∫ x, ‖g x‖^2 ∂μ) + 2*t*(Module.finrank ℝ E : ℝ) := by
  have ha : Measurable (fun x => -t • g x) := by fun_prop
  have hEq : (fun x => ‖-t • g x‖^2) = fun x => t^2*‖g x‖^2 := by
    funext x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have ⟨hi,hM⟩ := gaussianStep_second_moment μ ha (by positivity : 0 ≤ 2*t)
    (by rw [hEq]; exact hG.const_mul _)
  have hmap := interpolation_displacement_law (μ:=μ) g hg t
  have hmeas : Measurable (fun z : E × E => z.2-z.1) := by fun_prop
  have hnom : Measurable (fun x : E => ‖x‖^2) := by fun_prop
  rw [← hmap] at hi hM
  have hi' := (integrable_map_measure hnom.aestronglyMeasurable hmeas.aemeasurable).mp hi
  rw [integral_map hmeas.aemeasurable hnom.aestronglyMeasurable, hEq, integral_const_mul] at hM
  exact ⟨hi',hM⟩

/-- The error in the frozen drift on the very same Gaussian substep.
The only Fisher input is the score-moment integration-by-parts bound
of Chewi's Lemma 4.2.6. No endpoint convergence or entropy decay is assumed. -/
theorem interpolation_drift_error (g : E → E) (hg : LipschitzWith 1 g)
    {t h I : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) (hh : h ≤ 1/4) (hI : 0 ≤ I)
    (hG : Integrable (fun x => ‖g x‖^2) μ)
    (hfisher : (∫ y, ‖g y‖^2 ∂interpolationLaw g t μ) ≤ I+2*(Module.finrank ℝ E : ℝ)) :
    (∫ z, ‖g z.2-g z.1‖^2 ∂interpolationJoint g t μ) ≤ I/4+6*(Module.finrank ℝ E : ℝ)*h := by
  let ρ := interpolationJoint g t μ
  let d : ℝ := Module.finrank ℝ E
  let A := ∫ x, ‖g x‖^2 ∂μ
  let B := ∫ y, ‖g y‖^2 ∂interpolationLaw g t μ
  let R := ∫ z : E × E, ‖g z.2-g z.1‖^2 ∂ρ
  have hd : 0 ≤ d := by unfold d; positivity
  have hGm := hg.continuous.measurable
  have he : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
  have hκ := gaussianStep_markov (eulerMean g t) he (2*t)
  have hρ : ρ = μ ⊗ₘ lmcStep g t := gaussianJoint_eq_compProd μ (eulerMean g t) he (2*t)
  have hs : ρ.snd = interpolationLaw g t μ := by rw [hρ, Measure.snd_compProd]
  have hf : ρ.fst = μ := by rw [hρ, Measure.fst_compProd]
  have ⟨hII,hM⟩ := interpolation_displacement_moment g hGm ht hG
  have hq (z : E × E) : ‖g z.2-g z.1‖^2 ≤ ‖z.2-z.1‖^2 := by
    have hhg : ‖g z.2-g z.1‖ ≤ ‖z.2-z.1‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hg.dist_le_mul z.2 z.1
    exact pow_le_pow_left₀ (norm_nonneg _) hhg 2
  have hiR : Integrable (fun z : E × E => ‖g z.2-g z.1‖^2) ρ := by
    refine hII.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hq z
  have hR₁ : R ≤ t^2*A+2*t*d := (integral_mono hiR hII hq).trans_eq hM
  have hnorm : Measurable (fun x => ‖g x‖^2) := by fun_prop
  have hi₁ : Integrable (fun z : E × E => ‖g z.1‖^2) ρ := by
    rw [← hf] at hG
    exact (integrable_map_measure hnorm.aestronglyMeasurable measurable_fst.aemeasurable).mp hG
  have hsq (a b : E) : ‖a‖^2 ≤ 2*‖b‖^2 + 2*‖a-b‖^2 := by
    have htriangle : ‖a‖ ≤ ‖b‖ + ‖a-b‖ := by
      simpa only [sub_add_cancel, add_comm ‖a-b‖ ‖b‖] using norm_add_le (a-b) b
    have hx := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    nlinarith only [hx, sq_nonneg (‖b‖-‖a-b‖)]
  have hi₂ : Integrable (fun z : E × E => ‖g z.2‖^2) ρ := by
    refine ((hi₁.const_mul 2).add (hiR.const_mul 2)).mono' (hnorm.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)] using hsq (g z.2) (g z.1)
  have hnorm_fst : (∫ z : E × E, ‖g z.1‖^2 ∂ρ) = A := by
    dsimp only [A]
    rw [← hf]
    exact (integral_map measurable_fst.aemeasurable hnorm.aestronglyMeasurable).symm
  have hnorm_snd : (∫ z : E × E, ‖g z.2‖^2 ∂ρ) = B := by
    dsimp only [B]
    rw [← hs]
    exact (integral_map measurable_snd.aemeasurable hnorm.aestronglyMeasurable).symm
  have hA : A ≤ 2*B+2*R := by
    have hpoint (z : E × E) : ‖g z.1‖^2 ≤ 2*‖g z.2‖^2+2*‖g z.2-g z.1‖^2 := by
      rw [norm_sub_rev]
      exact hsq (g z.1) (g z.2)
    have ht : Integrable (fun z : E × E => 2*‖g z.2‖^2+2*‖g z.2-g z.1‖^2) ρ :=
      (hi₂.const_mul 2).add (hiR.const_mul 2)
    have ht' := integral_mono hi₁ ht hpoint
    let F : E × E → ℝ := fun z => 2*‖g z.2‖^2
    let G : E × E → ℝ := fun z => 2*‖g z.2-g z.1‖^2
    have hEval := integral_add (show Integrable F ρ from hi₂.const_mul 2)
      (show Integrable G ρ from hiR.const_mul 2)
    dsimp only [F,G] at hEval
    rw [hEval,integral_const_mul,integral_const_mul,hnorm_fst,hnorm_snd] at ht' 
    exact ht'
  have hB : B ≤ I+2*d := hfisher
  have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
  have hts : t^2 ≤ 1/16 := by
    have hhg := pow_le_pow_left₀ ht (hth.trans hh) 2
    norm_num at hhg ⊢
    exact hhg
  have ht2 := mul_le_mul_of_nonneg_left hA (sq_nonneg t)
  have hB2 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*t^2 by positivity)
  have hh2 := mul_le_mul_of_nonneg_right hts (show 0 ≤ 2*R by positivity)
  have hI2 := mul_le_mul_of_nonneg_right hts (show 0 ≤ 2*I by positivity)
  have htd : t^2*d ≤ t*d/4 := by
    have h₁ := mul_le_mul_of_nonneg_right (hth.trans hh) ht
    have h₂ := mul_le_mul_of_nonneg_right h₁ hd
    nlinarith only [h₂]
  have ht' := mul_le_mul_of_nonneg_right hth hd
  have hmid : R ≤ t^2*(2*B+2*R)+2*t*d :=
    hR₁.trans (add_le_add_left ht2 _)
  have hext : t^2*(2*B+2*R)+2*t*d ≤ (I+R)/8+3*t*d := by
    calc
      _ = (2*t^2)*B+t^2*(2*R)+2*t*d := by ring
      _ ≤ (2*t^2)*(I+2*d)+(1/16)*(2*R)+2*t*d :=
        add_le_add_left (add_le_add hB2 hh2) _
      _ = t^2*(2*I)+4*(t^2*d)+R/8+2*t*d := by ring
      _ ≤ _ := by linarith only [hI2,htd]
  have hcombine : R ≤ (I+R)/8+3*t*d := hmid.trans hext
  change R ≤ I/4+6*d*h
  nlinarith only [hcombine,ht',hI,mul_nonneg hd (ht.trans hth)]


/-- Exact left-to-right law of the substep, on a fixed independent
Gaussian probability space. Its integrability follows from the
bounded test, not an assumption on a time-dependent density. -/
theorem interpolationLaw_eq_map (g : E → E) (hg : Measurable g) (t : ℝ) :
    interpolationLaw g t μ =
      (μ.prod (stdGaussian E)).map (fun z => z.1-t • g z.1+Real.sqrt (2*t) • z.2) := by
  let a := eulerMean g t
  have ha : Measurable a := by unfold a eulerMean; fun_prop
  have hκ := gaussianStep_markov a ha (2*t)
  change (gaussianStep a (2*t)) ∘ₘ μ = _
  rw [← Measure.snd_compProd, ← gaussianJoint_eq_compProd μ a ha, Measure.snd, gaussianJoint,
    Measure.map_map measurable_snd (by fun_prop)]
  rfl

/-- Differentiate a bounded C¹ test against the actual substep marginal.
This is the frozen-drift Gaussian interpolation before Gaussian
integration by parts replaces the noise velocity with the Laplacian. -/
theorem interpolation_test_hasDerivAt (g : E → E) (hg : Measurable g)
    (hG : Integrable g μ) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {C D : ℝ} (hD : 0 ≤ D)
    (hfb : ∀ x, ‖f x‖ ≤ C) (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ D) :
    HasDerivAt (fun u => ∫ y, f y ∂interpolationLaw g u μ)
      (∫ z : E × E,
        fderiv ℝ f (z.1-t • g z.1+Real.sqrt (2*t) • z.2)
          (-g z.1+(Real.sqrt (2*t))⁻¹ • z.2) ∂μ.prod (stdGaussian E)) t := by
  let p := μ.prod (stdGaussian E)
  let T := fun u (z : E × E) => z.1-u • g z.1+Real.sqrt (2*u) • z.2
  let Df := fun u (z : E × E) => fderiv ℝ f (T u z) (-g z.1+(Real.sqrt (2*u))⁻¹ • z.2)
  let S := Ioi (t/2)
  let M := fun z : E × E => D*(‖g z.1‖+(Real.sqrt t)⁻¹*‖z.2‖)
  have hfun (u : ℝ) : (∫ y, f y ∂interpolationLaw g u μ) = ∫ z, f (T u z) ∂p := by
    rw [interpolationLaw_eq_map g hg u, integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
  simp_rw [hfun]
  have hS : S ∈ 𝓝 t := Ioi_mem_nhds (by change t/2 < t; linarith)
  have hfc := hf.continuous.measurable
  have hTc (u : ℝ) : Measurable (T u) := by unfold T; fun_prop
  have hdiffCont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hmeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun z => f (T u z)) p :=
    Eventually.of_forall fun u => (hfc.comp (hTc u)).aestronglyMeasurable
  have hp : IsProbabilityMeasure p := inferInstanceAs (IsProbabilityMeasure (μ.prod (stdGaussian E)))
  have hfi : Integrable (fun z => f (T t z)) p :=
    Integrable.of_bound ((hfc.comp (hTc t)).aestronglyMeasurable) C
      (Eventually.of_forall fun z => hfb (T t z))
  have hDfm : AEStronglyMeasurable (Df t) p := by
    unfold Df
    fun_prop
  have hzi : Integrable (fun z : E => z) (stdGaussian E) := IsGaussian.integrable_id
  have hMi : Integrable M p :=
    ((hG.norm.comp_fst _).add ((hzi.norm.comp_snd _).const_mul _)).const_mul D
  have hdom : ∀ᵐ z ∂p, ∀ u ∈ S, ‖Df u z‖ ≤ M z := by
    refine Eventually.of_forall fun z u hu => ?_
    have hu' : t/2 < u := hu
    have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsqle : Real.sqrt t ≤ Real.sqrt (2*u) := Real.sqrt_le_sqrt (by linarith)
    have hcoeff := inv_anti₀ hsqt hsqle
    have hsqu : 0 < Real.sqrt (2*u) := hsqt.trans_le hsqle
    have hb := norm_add_le (-g z.1) ((Real.sqrt (2*u))⁻¹ • z.2)
    rw [norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hsqu.le)] at hb
    have hb' := hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) _)
    exact ((fderiv ℝ f (T u z)).le_opNorm _).trans
      (mul_le_mul (hdf (T u z)) hb' (norm_nonneg _) hD)
  have hdiff : ∀ᵐ z ∂p, ∀ u ∈ S, HasDerivAt (fun v => f (T v z)) (Df u z) u := by
    refine Eventually.of_forall fun z u hu => ?_
    have hu' : 0 < 2*u := by have : t/2 < u := hu; linarith
    have hd1 := (hasDerivAt_id' u).const_mul 2
    have hd2 := (Real.hasDerivAt_sqrt hu'.ne').comp u hd1
    have hd2' : HasDerivAt (fun v : ℝ => Real.sqrt (2*v)) (Real.sqrt (2*u))⁻¹ u := by
      convert hd2 using 1
      · rfl
      · simp only [mul_one]
        field_simp [(Real.sqrt_pos.mpr hu').ne']
    have hd3 : HasDerivAt (fun v => T v z) (-g z.1+(Real.sqrt (2*u))⁻¹ • z.2) u := by
      have h3 := (((hasDerivAt_id' u).smul_const (g z.1)).const_sub z.1).add (hd2'.smul_const z.2)
      convert h3 using 1
      · simp only [one_smul]
    exact ((hf.differentiable (by norm_num) (T u z)).hasFDerivAt.comp_hasDerivAt u hd3)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hmeas hfi hDfm hdom hMi hdiff).2


end GaussianInterpolation

/-- Integration of the scalar entropy inequality, including endpoint
continuity, using an ordinary integrating factor on one closed substep. -/
theorem decay_on_step {K : ℝ → ℝ} {a b h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (hc : ContinuousOn K (Icc 0 h))
    (hd : ∀ t ∈ Ioo 0 h, ∃ k', HasDerivAt K k' t ∧ k' ≤ -a*K t+b) :
    K h ≤ Real.exp (-a*h)*K 0 + (1-Real.exp (-a*h))*(b/a) := by
  let F := fun t => Real.exp (a*t)*(K t-b/a)
  have hFc : ContinuousOn F (Icc 0 h) :=
    (by fun_prop : Continuous (fun t => Real.exp (a*t))).continuousOn.mul (hc.sub continuousOn_const)
  have hFd (t : ℝ) (ht : t ∈ Ioo 0 h) : ∃ k', HasDerivAt F k' t ∧ k' ≤ 0 := by
    obtain ⟨k',hK,hKv⟩ := hd t ht
    have hExp := ((hasDerivAt_id' t).const_mul a).exp
    have hF' := hExp.mul (hK.sub_const (b/a))
    refine ⟨Real.exp (a*t)*(a*(K t-b/a)+k'), ?_, ?_⟩
    · convert hF' using 1
      ring
    · apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hab : a*(b/a) = b := by field_simp
      nlinarith only [hab,hKv]
  have hanti : AntitoneOn F (Icc 0 h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 h) hFc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨k',hk',_⟩ := hFd t ht
      exact hk'.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨k',hk',hkn⟩ := hFd t ht
      simpa only [hk'.deriv] using hkn
  have hen := hanti (show (0:ℝ) ∈ Icc 0 h from ⟨le_rfl,hh⟩) (show h ∈ Icc 0 h from ⟨hh,le_rfl⟩) hh
  have hx := mul_le_mul_of_nonneg_left hen (Real.exp_pos (-a*h)).le
  have has : Real.exp (-a*h)*Real.exp (a*h) = 1 := by rw [← Real.exp_add]; simp
  unfold F at hx
  simp only [mul_zero, Real.exp_zero, one_mul, ← mul_assoc, has] at hx
  nlinarith only [hx]

/-- Compose the exact scalar differential rates across the finite grid,
without an accumulated error proportional to the full travel time. -/
theorem decay_on_grid {K : ℕ → ℝ} {a b h : ℝ}
    (hstep : ∀ n, K (n+1) ≤ Real.exp (-a*h)*K n + (1-Real.exp (-a*h))*(b/a)) (N : ℕ) :
    K N ≤ Real.exp (-a*(N:ℝ)*h)*K 0 + (1-Real.exp (-a*(N:ℝ)*h))*(b/a) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-a*h)).le
    have he : Real.exp (-a*((n+1:ℕ):ℝ)*h) = Real.exp (-a*h)*Real.exp (-a*(n:ℝ)*h) := by
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    rw [he]
    nlinarith only [hstep n,hm]

/-- KL functional at physical substep time, with the source orientation. -/
def interpolationEntropy (π : Measure E) (g : E → E) (h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (klDiv (interpolationLaw g t (lmcLaw g h n)) π).toReal

/-- The exact analytic interface for the remaining interpolation argument.
These are the genuine functional and Gibbs endpoints, not arbitrary
sequences or a postulated endpoint mixing theorem. -/
theorem exact_chain_entropy_of_substep_differential (π : Measure E) (g : E → E) (hg : Measurable g)
    {a b h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (N : ℕ)
    (hc : ∀ n, ContinuousOn (interpolationEntropy π g h n) (Icc 0 h))
    (hd : ∀ n t, t ∈ Ioo 0 h → ∃ k', HasDerivAt (interpolationEntropy π g h n) k' t ∧
      k' ≤ -a*interpolationEntropy π g h n t+b) :
    (klDiv (lmcLaw g h N) π).toReal ≤
      Real.exp (-a*(N:ℝ)*h)*(klDiv (stdGaussian E) π).toReal
        +(1-Real.exp (-a*(N:ℝ)*h))*(b/a) := by
  let K := fun n => (klDiv (lmcLaw g h n) π).toReal
  have hstep (n : ℕ) : K (n+1) ≤ Real.exp (-a*h)*K n+(1-Real.exp (-a*h))*(b/a) := by
    have hr := decay_on_step ha hh (hc n) (hd n)
    simpa only [interpolationEntropy,interpolationLaw_zero g hg,interpolationLaw_at_grid] using hr
  exact decay_on_grid hstep N


/-- Warm decay at the source time scale: the polynomial ceiling on χ
is only used to bound the logarithm of the actual Gaussian entropy. -/
theorem warm_schedule_decay {d u χ δ K A C' h : ℝ} (hd : 0 ≤ d) (hdu : d ≤ u)
    (hu : 1 ≤ u) (hχ : 1 ≤ χ) (hA : 1 ≤ A) (hχu : χ ≤ A*u^8)
    (hδ : 0 < δ) (_hK : 0 < K) (hδu : δ⁻¹ ≤ K*u)
    (hC : 0 < C') (hlarge : 24*(A+8)*K^2 ≤ C'^4)
    (hh : 0 < h) {N : ℕ} (hN : C'*χ*u/h ≤ N) :
    Real.exp (-(χ⁻¹)*(N:ℝ)*h)*(d/2)*Real.log χ ≤ δ^2 := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hχ₀ : 0 < χ := zero_lt_one.trans_le hχ
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hlog₀ := Real.log_nonneg hχ
  have hlogB : Real.log χ ≤ (A+8)*u := by
    have hle := Real.log_le_log hχ₀ hχu
    rw [Real.log_mul hA₀.ne' (pow_pos hu₀ _).ne', Real.log_pow] at hle
    norm_num at hle
    have hlogA := Real.log_le_sub_one_of_pos hA₀
    have hlogu := Real.log_le_sub_one_of_pos hu₀
    have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ A by linarith)
    nlinarith only [hle,hlogA,hlogu,hm]
  have hE : d/2*Real.log χ ≤ (A+8)*u^2 := by
    have hmul := mul_le_mul hdu hlogB hlog₀ hu₀.le
    have hd' : 0 ≤ d*Real.log χ := mul_nonneg hd hlog₀
    nlinarith only [hmul,hd']
  have htime : C'*u ≤ χ⁻¹*(N:ℝ)*h := by
    have hm := (div_le_iff₀ hh).1 hN
    have hx := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hχ₀.le)
    convert hx using 1
    · field_simp [hχ₀.ne']
    · ring
  have hdecay := Real.exp_le_exp.mpr (neg_le_neg htime)
  have hexp := Real.pow_div_factorial_le_exp (C'*u) (by positivity) 4
  norm_num at hexp
  have hδsq : 1 ≤ (K*u*δ)^2 := by
    have hx := mul_le_mul_of_nonneg_right hδu hδ.le
    rw [inv_mul_cancel₀ hδ.ne'] at hx
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hx 2
  have hbig : (A+8)*u^2 ≤ δ^2*Real.exp (C'*u) := by
    have hprod : 0 ≤ (A+8)*u^2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hδsq hprod
    have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ u^4*δ^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hexp (sq_nonneg δ)
    nlinarith only [h1,h2,h3]
  have hfinal := mul_le_mul hdecay (hE.trans hbig) (by positivity : 0 ≤ d/2*Real.log χ)
    (Real.exp_pos _).le
  have heq : Real.exp (-(C'*u))*(δ^2*Real.exp (C'*u)) = δ^2 := by
    rw [mul_comm (δ^2), ← mul_assoc, ← Real.exp_add]
    simp
  rw [heq] at hfinal
  rw [show -χ⁻¹*(N:ℝ)*h = -(χ⁻¹*(N:ℝ)*h) by ring, mul_assoc]
  exact hfinal

/-- Concrete source bias budget with the same step size already used
by the implementation theorem. -/
theorem exact_schedule_bias {cstep d δ : ℝ} (hc' : cstep ≤ 1/6) (hd : 0 < d) (hδ : 0 < δ) :
    let χ := fallbackChi d δ
    let h := fallbackH cstep d δ
    6*d*h/(χ⁻¹) ≤ δ^2 := by
  intro χ h
  have hχ : 0 < χ := by dsimp only [χ,fallbackChi]; positivity
  have he : 6*d*h/(χ⁻¹) = 6*cstep*δ^2 := by
    change 6*d*(cstep*δ^2/(d*χ))/χ⁻¹ = _
    field_simp [hd.ne',hχ.ne']
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg δ)]


/-- Compose the checked kernel, initial entropy, time integration, and
Pinsker at the actual Moreau Gibbs target. Smooth density entropy
differentiation with entropy–Fisher dissipation and finite endpoint KL
are explicit analytic obligations, not claims of this bridge. -/
theorem exact_moreau_kl_mixing_interface {V : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hV : StrongConvexOn univ s V) (hc : Continuous V) (h0 : V 0 = 0) (hn : ∀ x, 0 ≤ V x)
    {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (N : ℕ) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    let _ := FiniteDimensional.complete ℝ E
    let g := gradient W
    let π := gibbs W
    let m := 1/(1+1/s)
    let d : ℝ := Module.finrank ℝ E
    (∀ n, ContinuousOn (interpolationEntropy π g h n) (Icc 0 h)) →
    (∀ n t, t ∈ Ioo 0 h → ∃ k', HasDerivAt (interpolationEntropy π g h n) k' t ∧
      k' ≤ -m*interpolationEntropy π g h n t+6*d*h) →
    klDiv (lmcLaw g h N) π ≠ ∞ →
    Real.exp (-m*(N:ℝ)*h)*(d/2)*Real.log (1+1/s) ≤ δ^2 →
    6*d*h/m ≤ δ^2 →
    TVTransfer.eventTV (lmcLaw g h N) π ≤ δ := by
  intro W _ g π m d hCont hDe hFin hWarm hBias
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : 0 < m := by dsimp only [m]; positivity
  have hVcv := strongConvexOn_zero.mp (hV.mono hs.le)
  have hWD : Differentiable ℝ W := fun x => (MoreauFallback.unit_moreau_finite V hVcv hc x).differentiableAt
  have hWstr : StrongConvexOn univ m W := MoreauFallback.unit_moreau_fallback_curvature V hV hc hs
  have hg : Measurable g := moreau_gradient_measurable hVcv hc
  have hF : ConvexFun (fun y => (V y : EReal)) := convexFun_coe_iff.mpr hVcv
  have hFl : LowerSemicontinuous (fun y : E => (V y : EReal)) := (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hFp : IsProper (fun y : E => (V y : EReal)) := ⟨fun _ => EReal.bot_lt_coe _, ⟨0,EReal.coe_lt_top _⟩⟩
  have hWeq (x : E) : W x = V (prox (fun y => (V y : EReal)) x) +
      ‖prox (fun y => (V y : EReal)) x-x‖^2/2 := by
    simpa [W] using hF.toReal_moreauEnvelope hFl hFp (by norm_num : (0:ℝ) < 1) x
  have hWn (x : E) : 0 ≤ W x := by rw [hWeq]; exact add_nonneg (hn _) (by positivity)
  have hW₀ : W 0 = 0 := by
    have he := MoreauFallback.unit_prox_minimizes V hVcv hc (0:E) (0:E)
    have h := (hWeq (0:E)).trans_le he
    simp only [h0,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] at h
    exact le_antisymm h (hWn _)
  have hpZ := gibbs_integrable_of_mode hm hWstr hWD.continuous 0 (fun x => hW₀.symm ▸ hWn x)
  have hπ : IsProbabilityMeasure π := gibbs_probability hpZ
  have hρ := lmcLaw_probability g hg h N
  have hK0 := moreau_gaussianWarmKL hs hV hc h0 hn
  have hwpos : 0 ≤ d/2*Real.log (1+1/s) := by
    apply mul_nonneg (by dsimp only [d]; positivity)
    apply Real.log_nonneg
    have : 0 ≤ 1/s := by positivity
    linarith
  have hKL₀ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK0
  rw [ENNReal.toReal_ofReal hwpos] at hKL₀
  change (klDiv (stdGaussian E) π).toReal ≤ d/2*Real.log (1+1/s) at hKL₀
  have hKL := exact_chain_entropy_of_substep_differential π g hg hm hh N hCont hDe
  have hWarm' : Real.exp (-m*(N:ℝ)*h)*(klDiv (stdGaussian E) π).toReal ≤ δ^2 :=
    (mul_le_mul_of_nonneg_left hKL₀ (Real.exp_pos _).le).trans (by
      convert hWarm using 1
      ring)
  have hBias' : (1-Real.exp (-m*(N:ℝ)*h))*(6*d*h/m) ≤ δ^2 :=
    (mul_le_of_le_one_left (by dsimp only [d]; positivity) (by linarith [Real.exp_pos (-m*(N:ℝ)*h)])).trans hBias
  have hthe : (klDiv (lmcLaw g h N) π).toReal ≤ 2*δ^2 := by linarith only [hKL,hWarm',hBias']
  have hthe' := ENNReal.ofReal_le_ofReal hthe
  rw [ENNReal.ofReal_toReal hFin] at hthe'
  exact (TVTransfer.eventTV_le_sqrt_of_klDiv_le (by positivity) hthe').trans_eq (by
    rw [show 2*δ^2/2 = δ^2 by ring, Real.sqrt_sq hδ])


end

end ColdStartV13.ExactLMCMixing
