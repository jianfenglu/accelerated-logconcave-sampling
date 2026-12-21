import ColdStartV13.ExactLMCMixing
import ColdStartV13.HeatEquation
import ColdStartV13.RelativeDeBruijn

/-!
# Positive-time Euler mixture density

The kernel here is the law of X-t g(X)+√(2t)Z on its original
Gaussian product space. The drift freezes at X. We analyze this
same interpolated law, not a Langevin semigroup replacement.
-/

namespace ColdStartV13.EulerMixtureDensity

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Metric InnerProductSpace
open ColdStartV13.ApproxLMCTransfer ColdStartV13.ExactLMCMixing
open scoped ENNReal ProbabilityTheory Topology RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def kernel (g : E → E) (t : ℝ) (y x : E) : ℝ :=
  HeatEquation.prefactor E (2*t)*Real.exp (-‖eulerMean g t x-y‖^2/(4*t))

def density (g : E → E) (μ : Measure E) (t : ℝ) (y : E) : ℝ :=
  ∫ x, kernel g t y x ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prefactor_pos (t : ℝ) (ht : 0 < t) : 0 < HeatEquation.prefactor E (2*t) := by
  unfold HeatEquation.prefactor
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prefactor_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    HeatEquation.prefactor E (2*b) ≤ HeatEquation.prefactor E (2*a) := by
  have hb := ha.trans_le hab
  unfold HeatEquation.prefactor
  apply pow_le_pow_left₀ (by positivity)
  apply inv_anti₀ (by positivity)
  exact Real.sqrt_le_sqrt (by gcongr)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_pos (g : E → E) {t : ℝ} (ht : 0 < t) (x y : E) :
    0 < kernel g t y x :=
  mul_pos (prefactor_pos t ht) (Real.exp_pos _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_upper (g : E → E) {t : ℝ} (ht : 0 < t) (x y : E) :
    kernel g t y x ≤ HeatEquation.prefactor E (2*t) := by
  unfold kernel
  exact mul_le_of_le_one_right (prefactor_pos t ht).le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem kernel_integrable (g : E → E) (hg : Measurable g) (μ : Measure E) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (y : E) : Integrable (kernel g t y) μ := by
  apply Integrable.of_bound (C:=HeatEquation.prefactor E (2*t)) (by unfold kernel eulerMean; fun_prop)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (kernel_pos g ht x y).le]
    exact kernel_upper g ht x y

theorem density_eq_heat (g : E → E) (hg : Measurable g) (μ : Measure E)
    (t : ℝ) (y : E) :
    density g μ t y = HeatEquation.density (μ.map (eulerMean g t)) (2*t) y := by
  have hE : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
  unfold density kernel HeatEquation.density HeatEquation.normalizer
  rw [integral_const_mul, integral_map hE.aemeasurable (by unfold HeatEquation.weight; fun_prop)]
  congr 1
  have he : 2*(2*t) = 4*t := by ring
  simp only [HeatEquation.weight, he]

theorem law_eq_withDensity (g : E → E) (hg : Measurable g) (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    interpolationLaw g t μ = (volume : Measure E).withDensity
      (fun y => ENNReal.ofReal (density g μ t y)) := by
  let M := eulerMean g t
  have hM : Measurable M := by unfold M eulerMean; fun_prop
  have hμ : IsProbabilityMeasure (μ.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have hD := HeatEquation.gaussian_observation_density (μ.map M) (show 0 < 2*t by positivity)
  have hp : (μ.map M).prod (stdGaussian E) =
      (μ.prod (stdGaussian E)).map (Prod.map M id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (stdGaussian E) hM measurable_id
  rw [hp, Measure.map_map (by fun_prop) (hM.prodMap measurable_id)] at hD
  rw [interpolationLaw_eq_map g hg t]
  convert hD using 1
  · rfl
  · congr 1
    funext y
    rw [density_eq_heat g hg]

theorem density_contDiff_pos (g : E → E) (hg : Measurable g) (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (density g μ t) ∧ ∀ y, 0 < density g μ t y := by
  have hM : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
  have hμ : IsProbabilityMeasure (μ.map (eulerMean g t)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  rw [show density g μ t = HeatEquation.density (μ.map (eulerMean g t)) (2*t) from
    funext (density_eq_heat g hg μ t)]
  exact HeatEquation.gaussian_density_contDiff_pos (μ.map (eulerMean g t)) (by positivity)

theorem density_upper_on (g : E → E) (hg : Measurable g) (μ : Measure E) [IsProbabilityMeasure μ]
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (y : E) :
    density g μ t y ≤ HeatEquation.prefactor E (2*a) := by
  have ht := ha.trans_le hat
  have hI := kernel_integrable g hg μ ht y
  unfold density
  calc
    _ ≤ ∫ _x, HeatEquation.prefactor E (2*t) ∂μ :=
      integral_mono hI (integrable_const _) (fun x => kernel_upper g ht x y)
    _ = _ := by simp
    _ ≤ _ := prefactor_antitone ha hat

/-- Common positive Gaussian lower envelope on a closed time window.
No tail assumption on the original law: one ball of positive mass is
enough. The linear bound is exact for the unit Moreau gradient. -/
theorem density_lower_on (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c R : ℝ, 0 < c ∧ 0 ≤ R ∧ ∀ t ∈ Icc a b, ∀ y,
      c*Real.exp (- (R+‖y‖)^2/(4*a)) ≤ density g μ t y := by
  obtain ⟨n,hn⟩ := exists_pos_ball (μ:=μ) (0:E) (by infer_instance : NeZero μ).out
  let U := ball (0:E) (n:ℝ)
  let R := (1+b)*(n:ℝ)
  let c := (μ U).toReal*HeatEquation.prefactor E (2*b)
  have hb := ha.trans_le hab
  have hcn : 0 < (μ U).toReal :=
    ENNReal.toReal_pos (ne_of_gt hn) (measure_ne_top _ _)
  have hc : 0 < c := mul_pos hcn (prefactor_pos b hb)
  refine ⟨c,R,hc,by unfold R; positivity,?_⟩
  intro t ht y
  have ht0 := ha.trans_le ht.1
  let m := HeatEquation.prefactor E (2*b)*Real.exp (-(R+‖y‖)^2/(4*a))
  have hnom (x : E) (hx : x ∈ U) : ‖eulerMean g t x-y‖ ≤ R+‖y‖ := by
    have hnx : ‖x‖ ≤ n := (mem_ball_zero_iff.mp hx).le
    have he (x : E) : ‖eulerMean g t x‖ ≤ (1+t)*‖x‖ := by
      unfold eulerMean
      have h := norm_sub_le x (t • g x)
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at h
      have hh := mul_le_mul_of_nonneg_left (hg1 x) ht0.le
      nlinarith only [h,hh]
    have hgrow := (he x).trans (mul_le_mul (by linarith only [ht.2] : 1+t ≤ 1+b) hnx
      (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans (add_le_add_left hgrow _)
  have hpoint (x : E) (hx : x ∈ U) : m ≤ kernel g t y x := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (hnom x hx) 2
    apply mul_le_mul (prefactor_antitone ht0 ht.2) _ (Real.exp_pos _).le (prefactor_pos t ht0).le
    apply Real.exp_le_exp.mpr
    have ha' : 0 < 4*a := by positivity
    have ht' : 0 < 4*t := by positivity
    simp only [neg_div, neg_le_neg_iff]
    exact (div_le_div_of_nonneg_right he ht'.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) ha' (by linarith only [ht.1]))
  have hi := kernel_integrable g hg μ ht0 y
  have hle : (∫ _x in U, m ∂μ) ≤ ∫ x, kernel g t y x ∂μ := by
    refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn
      measurableSet_ball hpoint).trans ?_
    exact setIntegral_le_integral hi (Eventually.of_forall fun x => (kernel_pos g ht0 x y).le)
  rw [setIntegral_const, smul_eq_mul] at hle
  simpa only [c,m,mul_assoc,measureReal_def,density] using hle

def velocityKernel (g : E → E) (t : ℝ) (y x : E) : ℝ :=
  kernel g t y x * (-(Module.finrank ℝ E : ℝ)/(2*t) + ‖eulerMean g t x-y‖^2/(4*t^2)
    + inner ℝ (eulerMean g t x-y) (g x)/(2*t))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prefactor_log_form {t : ℝ} (ht : 0 < t) :
    HeatEquation.prefactor E (2*t) =
      Real.exp (-(Module.finrank ℝ E : ℝ)/2*Real.log (4*Real.pi*t)) := by
  rw [← Real.exp_log (prefactor_pos t ht)]
  congr 1
  unfold HeatEquation.prefactor
  rw [Real.log_pow, Real.log_inv, Real.log_sqrt (by positivity)]
  rw [show 2*Real.pi*(2*t) = 4*Real.pi*t by ring]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prefactor_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => HeatEquation.prefactor E (2*u))
      (-(Module.finrank ℝ E : ℝ)/(2*t)*HeatEquation.prefactor E (2*t)) t := by
  have hl := (((hasDerivAt_id' t).const_mul (4*Real.pi)).log
    (show 4*Real.pi*t ≠ 0 by positivity)).const_mul (-(Module.finrank ℝ E : ℝ)/2)
  have hh := hl.exp
  have he : (fun u => Real.exp (-(Module.finrank ℝ E : ℝ)/2*Real.log (4*Real.pi*u))) =ᶠ[𝓝 t]
      (fun u => HeatEquation.prefactor E (2*u)) :=
    Filter.mem_of_superset (Ioi_mem_nhds ht) (fun u hu => (prefactor_log_form (E:=E) (show 0 < u from hu)).symm)
  convert hh.congr_of_eventuallyEq he.symm using 1
  rw [prefactor_log_form (E:=E) ht]
  field_simp [ht.ne', Real.pi_ne_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_hasDerivAt (g : E → E) {t : ℝ} (ht : 0 < t) (y x : E) :
    HasDerivAt (fun u => kernel g u y x) (velocityKernel g t y x) t := by
  let R := fun u => eulerMean g u x-y
  have hR : HasDerivAt R (-g x) t := by
    unfold R eulerMean
    simpa only [id_eq,one_smul,zero_sub] using
      ((((hasDerivAt_id' t).smul_const (g x)).const_sub x).sub_const y)
  have hR2 : HasDerivAt (fun u => -‖R u‖^2) (2*inner ℝ (R t) (g x)) t := by
    have h := hR.norm_sq.neg
    convert h using 1; simp
  have ht4 : 4*t ≠ 0 := by positivity
  have hD := (hR2.div ((hasDerivAt_id' t).const_mul 4) ht4).exp
  have hK := (prefactor_hasDerivAt (E:=E) ht).mul hD
  have h := hK
  unfold kernel velocityKernel
  convert h using 1
  simp only [R,kernel,Pi.div_apply]
  field_simp [ht.ne']
  ring


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The prefactor and both polynomial factors in the exact time
derivative can be absorbed by doubling the variance. The drift
contributes only its first position-dependent norm. -/
theorem velocityKernel_bound {g : E → E} {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (x y : E) :
    let A := (Module.finrank ℝ E : ℝ)/(2*a)+(8*b)/(4*a^2)+(1+8*b)/(2*a)
    let r := ‖eulerMean g t x-y‖
    ‖velocityKernel g t y x‖ ≤
      HeatEquation.prefactor E (2*a)*A*(1+‖g x‖)*Real.exp (-r^2/(8*t)) := by
  intro A r
  have ht₀ := ha.trans_le ht.1
  have hb := ht₀.trans_le ht.2
  let d : ℝ := Module.finrank ℝ E
  let p := Real.exp (-r^2/(8*t))
  let G := ‖g x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hG : 0 ≤ G := norm_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hp₁ : p ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hpsq : p*r^2 ≤ 8*b := by
    let q := r^2/(8*t)
    have hq : 0 ≤ q := by unfold q; positivity
    have hq' : q ≤ Real.exp q := by linarith only [Real.add_one_le_exp q]
    have h := mul_le_mul_of_nonneg_left hq' hp
    change p*q ≤ p*Real.exp q at h
    have hcancel : p*Real.exp q = 1 := by
      change Real.exp (-(r^2)/(8*t))*Real.exp q = 1
      rw [← Real.exp_add, show -(r^2)/(8*t)+q = 0 by unfold q; ring, Real.exp_zero]
    rw [hcancel] at h
    have he : q*(8*t) = r^2 := by unfold q; field_simp
    have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ 8*t by positivity)
    rw [mul_assoc, he, one_mul] at h1
    exact h1.trans (by linarith only [ht.2])
  have hpr : p*r ≤ 1+8*b := by
    have h := mul_le_mul_of_nonneg_left (show r ≤ 1+r^2 by nlinarith only [sq_nonneg (r-1)]) hp
    nlinarith only [h,hp₁,hpsq]
  have hdt : d/(2*t) ≤ d/(2*a) :=
    div_le_div_of_nonneg_left (by unfold d; positivity) (by positivity) (by linarith only [ht.1])
  have hts : 4*a^2 ≤ 4*t^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht.1 2) (by norm_num)
  have hc1 : p*(d/(2*t)) ≤ d/(2*a) :=
    (mul_le_of_le_one_left (by unfold d; positivity) hp₁).trans hdt
  have hc2 : p*(r^2/(4*t^2)) ≤ (8*b)/(4*a^2) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hpsq (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hts)
  have hc3 : p*(r*G/(2*t)) ≤ ((1+8*b)/(2*a))*G := by
    rw [← mul_div_assoc, ← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hpr (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [ht.1]))) hG
  have htriangle : |-(d/(2*t))+r^2/(4*t^2)+inner ℝ (eulerMean g t x-y) (g x)/(2*t)|
      ≤ d/(2*t)+r^2/(4*t^2)+r*G/(2*t) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) ?_)
    · simp only [abs_neg,abs_of_nonneg (show 0 ≤ d/(2*t) by unfold d; positivity),
        abs_of_nonneg (show 0 ≤ r^2/(4*t^2) by positivity)]
    · rw [abs_div, abs_of_pos (show 0 < 2*t by positivity)]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
  have hk : kernel g t y x = HeatEquation.prefactor E (2*t)*p*p := by
    unfold kernel p
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    change -(r^2)/(4*t) = -(r^2)/(8*t) + -(r^2)/(8*t)
    ring
  have hbound : p*(d/(2*t)+r^2/(4*t^2)+r*G/(2*t)) ≤ A*(1+G) := by
    have h2 := mul_nonneg (show 0 ≤ d/(2*a)+(8*b)/(4*a^2) by unfold d; positivity) hG
    have h3 : 0 ≤ (1+8*b)/(2*a) := by positivity
    dsimp only [A]
    nlinarith only [hc1,hc2,hc3,h2,h3]
  have hPa := (prefactor_pos (E:=E) a ha).le
  have hPt := (prefactor_pos (E:=E) t ht₀).le
  unfold velocityKernel
  rw [neg_div]
  change ‖kernel g t y x*(-(d/(2*t))+r^2/(4*t^2)+inner ℝ (eulerMean g t x-y) (g x)/(2*t))‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (kernel_pos g ht₀ x y).le, Real.norm_eq_abs, hk]
  calc
    _ ≤ HeatEquation.prefactor E (2*t)*p*p*(d/(2*t)+r^2/(4*t^2)+r*G/(2*t)) :=
      mul_le_mul_of_nonneg_left htriangle (by positivity)
    _ = (HeatEquation.prefactor E (2*t)*p)*(p*(d/(2*t)+r^2/(4*t^2)+r*G/(2*t))) := by ring
    _ ≤ (HeatEquation.prefactor E (2*a)*p)*(A*(1+G)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (prefactor_antitone ha ht.1) hp) hbound
        (by positivity) (by positivity)
    _ = _ := by ring


def densityVelocity (g : E → E) (μ : Measure E) (t : ℝ) (y : E) : ℝ :=
  ∫ x, velocityKernel g t y x ∂μ

/-- The time derivative is for the actual moving-center density, with
only the first frozen drift moment needed to differentiate under μ. -/
theorem density_hasDerivAt (g : E → E) (hg : Measurable g) (μ : Measure E) [IsFiniteMeasure μ]
    (hgI : Integrable g μ) {t : ℝ} (ht : 0 < t) (y : E) :
    HasDerivAt (fun u => density g μ u y) (densityVelocity g μ t y) t := by
  let a := t/2
  let b := 2*t
  let S := Icc a b
  let d : ℝ := Module.finrank ℝ E
  let A := d/(2*a)+(8*b)/(4*a^2)+(1+8*b)/(2*a)
  let K := HeatEquation.prefactor E (2*a)*A
  have ha : 0 < a := by unfold a; positivity
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by unfold a; linarith) (by unfold b; linarith)
  have hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (kernel g u y) μ :=
    Eventually.of_forall fun u => by unfold kernel eulerMean; fun_prop
  have hv : AEStronglyMeasurable (velocityKernel g t y) μ := by
    unfold velocityKernel kernel eulerMean
    fun_prop
  have hbound : Integrable (fun x => K*(1+‖g x‖)) μ :=
    ((integrable_const (1:ℝ)).add hgI.norm).const_mul _
  have hdom : ∀ᵐ x ∂μ, ∀ u ∈ S, ‖velocityKernel g u y x‖ ≤ K*(1+‖g x‖) := by
    refine Eventually.of_forall fun x u hu => ?_
    have hnon : 0 ≤ K*(1+‖g x‖) := by
      dsimp only [K,A,d,a,b]
      have hpf := (prefactor_pos (E:=E) (t/2) (by positivity)).le
      positivity
    refine (velocityKernel_bound ha hu x y).trans (mul_le_of_le_one_right hnon ?_)
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by have hu' := ha.trans_le hu.1; positivity))
  have hd : ∀ᵐ x ∂μ, ∀ u ∈ S, HasDerivAt (fun v => kernel g v y x) (velocityKernel g u y x) u :=
    Eventually.of_forall fun x u hu => kernel_hasDerivAt g (ha.trans_le hu.1) y x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hm (kernel_integrable g hg μ ht y)
    hv hdom hbound hd).2

/-- Log density on a compact positive-time window has only quadratic
growth, despite the moving mixture and regardless of tail smoothness
of the underlying law. -/
theorem log_density_quadratic_on (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y, |Real.log (density g μ t y)| ≤ C*(1+‖y‖^2) := by
  obtain ⟨c,R,hc,hR,hl⟩ := density_lower_on g hg hg1 μ ha hab
  let F := HeatEquation.prefactor E (2*a)
  have hF : 0 < F := prefactor_pos a ha
  let C := |Real.log c|+|Real.log F|+(1+R^2)/(2*a)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro t ht y
  have ht0 := ha.trans_le ht.1
  have hp := (density_contDiff_pos g hg μ ht0).2 y
  have hlo := Real.log_le_log (show 0 < c*Real.exp (-(R+‖y‖)^2/(4*a)) by positivity) (hl t ht y)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div] at hlo
  have hup := Real.log_le_log hp (density_upper_on g hg μ ha ht.1 y)
  change Real.log (density g μ t y) ≤ Real.log F at hup
  have hs : (R+‖y‖)^2/(4*a) ≤ (R^2+‖y‖^2)/(2*a) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 4*a) (by positivity : 0 < 2*a)]
    have h := mul_le_mul_of_nonneg_right (sq_nonneg (R-‖y‖)) ha.le
    nlinarith only [h]
  have hscale : (R^2+‖y‖^2)/(2*a) ≤ ((1+R^2)/(2*a))*(1+‖y‖^2) := by
    rw [← mul_div_right_comm, div_le_div_iff_of_pos_right (by positivity : 0 < 2*a)]
    nlinarith only [sq_nonneg ‖y‖, mul_nonneg (sq_nonneg R) (sq_nonneg ‖y‖)]
  have hscale₁ := mul_le_mul_of_nonneg_left (show 1 ≤ 1+‖y‖^2 from le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg (Real.log c))
  have hscale₂ := mul_le_mul_of_nonneg_left (show 1 ≤ 1+‖y‖^2 from le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg (Real.log F))
  have hx := le_abs_self (Real.log F)
  have hx' := neg_le_abs (Real.log c)
  have hC1 : |Real.log c| * (1+‖y‖^2)+((1+R^2)/(2*a))*(1+‖y‖^2) ≤ C*(1+‖y‖^2) := by
    dsimp only [C]
    nlinarith only [mul_nonneg (abs_nonneg (Real.log F)) (show 0 ≤ 1+‖y‖^2 by positivity)]
  have hC2 : |Real.log F| * (1+‖y‖^2) ≤ C*(1+‖y‖^2) := by
    dsimp only [C]
    nlinarith only [mul_nonneg (show 0 ≤ |Real.log c|+(1+R^2)/(2*a) by positivity)
      (show 0 ≤ 1+‖y‖^2 by positivity)]
  have hxF : |Real.log F| ≤ |Real.log F| * (1+‖y‖^2) := by
    simpa only [mul_one] using hscale₂
  apply abs_le.mpr
  exact ⟨by linarith only [hlo,hs,hscale,hscale₁,hx',hC1],
    hup.trans (hx.trans (hxF.trans hC2))⟩


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_add_sq_bound (x y : E) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]

/-- Every genuine finite Euler iterate has some positive Gaussian
exponential moment. The modulus may depend on the iterate; the
argument uses no stronger assumption on the manuscript potential. -/
theorem lmc_exp_moment (g : E → E) (hg : Measurable g) {h : ℝ} (hh : 0 < h)
    (hcontract : ∀ x, ‖eulerMean g h x‖ ≤ ‖x‖) (n : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ Integrable (fun x => Real.exp (θ*‖x‖^2)) (lmcLaw g h n) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨θg,hθg,hG⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  induction n with
  | zero => exact ⟨θg,hθg,hG⟩
  | succ n ih =>
    obtain ⟨θp,hθp,hP⟩ := ih
    let μ := lmcLaw g h n
    have hμ := lmcLaw_probability g hg h n
    let θ := min (θp/2) (θg/(4*h))
    have hθ : 0 < θ := lt_min (by positivity) (by positivity)
    refine ⟨θ,hθ,?_⟩
    let T := fun z : E × E => z.1-h • g z.1+Real.sqrt (2*h) • z.2
    have hT : Measurable T := by unfold T; fun_prop
    have hmap := interpolationLaw_eq_map g hg h (μ:=μ)
    change Integrable (fun x => Real.exp (θ*‖x‖^2)) (interpolationLaw g h μ)
    rw [hmap]
    apply (integrable_map_measure (by fun_prop) hT.aemeasurable).2
    have hm : Integrable (fun p : E × E => Real.exp (θp*‖p.1‖^2)*Real.exp (θg*‖p.2‖^2))
        (μ.prod (stdGaussian E)) := hP.mul_prod hG
    refine hm.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk := norm_add_sq_bound (eulerMean g h z.1) (Real.sqrt (2*h) • z.2)
    rw [norm_smul, mul_pow, Real.norm_eq_abs,sq_abs, Real.sq_sqrt (by positivity)] at hk
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hcontract z.1) 2
    have hb := mul_le_mul_of_nonneg_right (min_le_left (θp/2) (θg/(4*h))) (sq_nonneg ‖z.1‖)
    have hc := (le_div_iff₀ (show 0 < 4*h by positivity)).1 (min_le_right (θp/2) (θg/(4*h)))
    have he := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z.2‖)
    have hca := mul_le_mul_of_nonneg_left ha hθ.le
    have hd := mul_le_mul_of_nonneg_left hk hθ.le
    change θ*‖T z‖^2 ≤ _
    change θ*‖T z‖^2 ≤ _ at hd
    nlinarith only [hb,he,hca,hd]


/-- The actual Euler density and its time derivative have a common
Gaussian envelope on a compact positive-time window. Integrability
against any fixed polynomial in y then follows. -/
theorem density_velocity_gauss_envelope (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] {θ a b : ℝ} (hθ : 0 < θ)
    (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ t ∈ Icc a b, ∀ y,
      density g μ t y ≤ C*Real.exp (-η*‖y‖^2) ∧
      ‖densityVelocity g μ t y‖ ≤ C*Real.exp (-η*‖y‖^2) := by
  have hb := ha.trans_le hab
  let η := min (1/(16*b)) (θ/(4*(1+b)^2))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let A := (Module.finrank ℝ E : ℝ)/(2*a)+(8*b)/(4*a^2)+(1+8*b)/(2*a)
  have hA : 0 ≤ A := by unfold A; positivity
  let P := HeatEquation.prefactor E (2*a)
  have hP : 0 ≤ P := (prefactor_pos a ha).le
  let F := fun x => (1+‖g x‖)*Real.exp ((θ/2)*‖x‖^2)
  have hFn (x : E) : 0 ≤ F x := by unfold F; positivity
  have hFi : Integrable F μ := by
    have hB : Integrable (fun x => (2+2/θ)*Real.exp (θ*‖x‖^2)) μ := hM.const_mul _
    refine hB.mono' (by unfold F; fun_prop) (Eventually.of_forall fun x => ?_)
    let r := ‖x‖
    let p := Real.exp (-(θ/2)*r^2)
    have hp : 0 ≤ p := (Real.exp_pos _).le
    have hp₁ : p ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hpr : p*r^2 ≤ 2/θ := by
      let z := θ/2*r^2
      have hz : z ≤ Real.exp z := by linarith only [Real.add_one_le_exp z]
      have he := mul_le_mul_of_nonneg_left hz hp
      have hpz : p*Real.exp z = 1 := by
        rw [← Real.exp_add]
        simp [z]
      rw [hpz] at he
      apply (le_div_iff₀ hθ).2
      dsimp only [z] at he
      nlinarith only [he]
    have hrn := hg1 x
    have hr := mul_le_mul_of_nonneg_left (show r ≤ 1+r^2 by nlinarith only [sq_nonneg (r-1)]) hp
    have hpr' := mul_le_mul_of_nonneg_left hrn hp
    have he : Real.exp ((θ/2)*r^2) = p*Real.exp (θ*r^2) := by
      unfold p
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_of_nonneg (hFn x)]
    change (1+‖g x‖)*Real.exp ((θ/2)*r^2) ≤ (2+2/θ)*Real.exp (θ*r^2)
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hp₁,hpr,hr,hpr']) (Real.exp_pos _).le
  let C := P*(1+A)*(∫ x, F x ∂μ)
  have hC : 0 ≤ C := by unfold C; exact mul_nonneg (by positivity) (integral_nonneg hFn)
  refine ⟨C,η,hC,hη,?_⟩
  intro t ht y
  have ht0 := ha.trans_le ht.1
  let H := fun x => P*(1+A)*Real.exp (-η*‖y‖^2)*F x
  have hHi : Integrable H μ := hFi.const_mul _
  have hbound (x : E) : kernel g t y x ≤ H x ∧ ‖velocityKernel g t y x‖ ≤ H x := by
    let r := ‖eulerMean g t x-y‖
    have he : ‖eulerMean g t x‖ ≤ (1+b)*‖x‖ := by
      have h := norm_sub_le x (t • g x)
      rw [norm_smul,Real.norm_of_nonneg ht0.le] at h
      have hc := mul_le_mul ht.2 (hg1 x) (norm_nonneg _) hb.le
      change ‖eulerMean g t x‖ ≤ _
      unfold eulerMean
      nlinarith only [h,hc]
    have hY : ‖y‖^2 ≤ 2*r^2+2*(1+b)^2*‖x‖^2 := by
      have h1 := norm_add_sq_bound (y-eulerMean g t x) (eulerMean g t x)
      rw [sub_add_cancel,norm_sub_rev] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      rw [mul_pow] at h2
      nlinarith only [h1,h2]
    have hηA : 2*η ≤ (8*t)⁻¹ := by
      have h1 : η*(16*b) ≤ 1 :=
        (le_div_iff₀ (show 0 < 16*b by positivity)).1 (min_le_left (1/(16*b)) (θ/(4*(1+b)^2)))
      have h2 := mul_le_mul_of_nonneg_left ht.2 hη.le
      have h3 : 2*η ≤ 1/(8*t) :=
        (le_div_iff₀ (show 0 < 8*t by positivity)).2 (by nlinarith only [h1,h2])
      simpa only [one_div] using h3
    have hηB : 2*η*(1+b)^2 ≤ θ/2 := by
      have h1 : η*(4*(1+b)^2) ≤ θ :=
        (le_div_iff₀ (show 0 < 4*(1+b)^2 by positivity)).1
          (min_le_right (1/(16*b)) (θ/(4*(1+b)^2)))
      nlinarith only [h1]
    have hY' := mul_le_mul_of_nonneg_left hY hη.le
    have hA' := mul_le_mul_of_nonneg_right hηA (sq_nonneg r)
    have hB' := mul_le_mul_of_nonneg_right hηB (sq_nonneg ‖x‖)
    have hGauss : Real.exp (-r^2/(8*t)) ≤ Real.exp (-η*‖y‖^2)*Real.exp ((θ/2)*‖x‖^2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_div,div_eq_mul_inv]
      nlinarith only [hY',hA',hB']
    have hb1 : kernel g t y x ≤ P*Real.exp (-r^2/(8*t)) := by
      unfold kernel
      apply mul_le_mul (prefactor_antitone ha ht.1) _ (Real.exp_pos _).le hP
      apply Real.exp_le_exp.mpr
      change -(r^2)/(4*t) ≤ -(r^2)/(8*t)
      simp only [neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hb2 := velocityKernel_bound (g:=g) ha ht x y
    have hPos (a' : ℝ) (ha' : 0 ≤ a') : 0 ≤ P*a'*(1+‖g x‖) := by positivity
    have hCt : P*(1+A)*Real.exp (-η*‖y‖^2)*F x =
        (P*(1+A)*(1+‖g x‖))*(Real.exp (-η*‖y‖^2)*Real.exp ((θ/2)*‖x‖^2)) := by
      unfold F
      ring
    change kernel g t y x ≤ P*(1+A)*Real.exp (-η*‖y‖^2)*F x ∧
      ‖velocityKernel g t y x‖ ≤ P*(1+A)*Real.exp (-η*‖y‖^2)*F x
    rw [hCt]
    refine ⟨hb1.trans ?_, hb2.trans ?_⟩
    · apply mul_le_mul _ hGauss (Real.exp_pos _).le (hPos _ (by positivity))
      have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ 1+A from le_add_of_nonneg_right hA) hP
      have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 1+‖g x‖ from le_add_of_nonneg_right (norm_nonneg _))
        (mul_nonneg hP (by positivity : 0 ≤ 1+A))
      nlinarith only [h1,h2]
    · apply mul_le_mul _ hGauss (Real.exp_pos _).le (hPos _ (by positivity))
      have h1 : P*A ≤ P*(1+A) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by norm_num)) hP
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hE : (∫ x, H x ∂μ) = C*Real.exp (-η*‖y‖^2) := by
    unfold H C
    rw [integral_const_mul]
    ring
  refine ⟨(integral_mono (kernel_integrable g hg μ ht0 y) hHi (fun x => (hbound x).1)).trans_eq hE,?_⟩
  have hVi : Integrable (velocityKernel g t y) μ :=
    hHi.mono' (by unfold velocityKernel kernel eulerMean; fun_prop)
      (Eventually.of_forall fun x => (hbound x).2)
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hVi.norm hHi
    (fun x => (hbound x).2)).trans_eq hE)


theorem polynomial_gauss_integrable {η : ℝ} (hη : 0 < η) :
    Integrable (fun y : E => (1+‖y‖^2)*Real.exp (-η*‖y‖^2)) (volume : Measure E) := by
  have hB : Integrable (fun y : E => (1+2/η)*Real.exp (-(η/2)*‖y‖^2)) (volume : Measure E) := by
    convert (quadratic_integrable (E:=E) hη).const_mul (1+2/η) using 1
    funext y
    unfold quadratic
    ring_nf
  refine hB.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  let r := ‖y‖
  let p := Real.exp (-(η/2)*r^2)
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hp₁ : p ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hpsq : p*r^2 ≤ 2/η := by
    let q := η/2*r^2
    have hq : q ≤ Real.exp q := by linarith only [Real.add_one_le_exp q]
    have hh := mul_le_mul_of_nonneg_left hq hp
    have he : p*Real.exp q = 1 := by rw [← Real.exp_add]; simp [q]
    rw [he] at hh
    apply (le_div_iff₀ hη).2
    dsimp only [q] at hh
    nlinarith only [hh]
  rw [Real.norm_of_nonneg (by positivity)]
  change (1+r^2)*Real.exp (-η*r^2) ≤ (1+2/η)*p
  have he : Real.exp (-η*r^2) = p*p := by
    unfold p
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hp₁,hpsq]) hp

open RelativeDeBruijn

/-- At positive time the exact KL of the frozen Euler interpolation is
differentiable as a real-valued function. This identity precedes
further integration by parts for Fisher dissipation. -/
theorem euler_kl_hasDerivAt (g : E → E) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] (hgI : Integrable g μ)
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {q : E → ℝ} (hq : Continuous q) (hqp : ∀ y, 0 < q y) (hqI : Integrable q (volume : Measure E))
    {B : ℝ} (_hB : 0 ≤ B) (hqGrowth : ∀ y, |Real.log (q y)| ≤ B*(1+‖y‖^2))
    {t : ℝ} (ht : 0 < t) :
    (klDiv (interpolationLaw g t μ) (densityLaw volume q) ≠ ∞) ∧
    HasDerivAt (fun u => (klDiv (interpolationLaw g u μ) (densityLaw volume q)).toReal)
      (∫ y, densityVelocity g μ t y * logRatio (density g μ t) q y ∂(volume : Measure E)) t := by
  let a := t/2
  let b := 2*t
  let S := Icc a b
  let p := density g μ
  let v := densityVelocity g μ
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by unfold a b; linarith
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by unfold a; linarith) (by unfold b; linarith)
  have hts : t ∈ S := ⟨by unfold a; linarith,by unfold b; linarith⟩
  obtain ⟨A,hA,hlog⟩ := log_density_quadratic_on g hg hg1 μ ha hab
  obtain ⟨C,η,hC,hη,hGauss⟩ := density_velocity_gauss_envelope g hg hg1 μ hθ hM ha hab
  have hlogR (u : ℝ) (hu : u ∈ S) (y : E) :
      ‖logRatio (p u) q y‖ ≤ (A+B)*(1+‖y‖^2) := by
    unfold logRatio
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (hlog u hu y) (hqGrowth y)).trans_eq (by ring))
  have hcP (u : ℝ) (hu : 0 < u) := (density_contDiff_pos g hg μ hu).1.continuous
  have hpp (u : ℝ) (hu : 0 < u) := (density_contDiff_pos g hg μ hu).2
  have hpI (u : ℝ) (hu : 0 < u) : Integrable (p u) (volume : Measure E) := by
    have hMe : Measurable (eulerMean g u) := by unfold eulerMean; fun_prop
    have hμ : IsProbabilityMeasure (μ.map (eulerMean g u)) :=
      (Measure.isProbabilityMeasure_map_iff hMe.aemeasurable).mpr inferInstance
    rw [show p u = HeatEquation.density (μ.map (eulerMean g u)) (2*u) by
      funext y; exact density_eq_heat g hg μ u y]
    exact HeatEquation.density_integrable_volume _ (by positivity)
  have hEnt_eq (u : ℝ) (hu : 0 < u) :
      (klDiv (interpolationLaw g u μ) (densityLaw volume q)).toReal =
        ∫ y, entropyDensity (p u) q y ∂(volume : Measure E) := by
    rw [law_eq_withDensity g hg μ hu]
    exact klDiv_densityLaw _ (p u) q (hcP u hu) hq (hpp u hu) hqp (hpI u hu) hqI
  have hLI (u : ℝ) (hu : u ∈ S) : Integrable (fun y => p u y*logRatio (p u) q y) (volume : Measure E) := by
    have hu0 := ha.trans_le hu.1
    have h := (polynomial_gauss_integrable (E:=E) hη).const_mul (C*(A+B))
    have hLog : Continuous (logRatio (p u) q) :=
      ((hcP u hu0).log (fun y => (hpp u hu0 y).ne')).sub (hq.log (fun y => (hqp y).ne'))
    refine h.mono' ((hcP u hu0).mul hLog).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hpp u hu0 y).le]
    exact (mul_le_mul (hGauss u hu y).1 (hlogR u hu y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hEntI : Integrable (entropyDensity (p t) q) (volume : Measure E) :=
    ((hLI t hts).sub (hpI t ht)).add hqI
  refine ⟨?_,?_⟩
  · rw [law_eq_withDensity g hg μ ht]
    exact klDiv_densityLaw_finite _ (p t) q (hcP t ht) hq (hpp t ht) hqp (hpI t ht) hqI hEntI
  have hT (u : ℝ) (hu : u ∈ S) (y : E) :
      HasDerivAt (fun s => entropyDensity (p s) q y) (v u y*logRatio (p u) q y) u := by
    have hu0 := ha.trans_le hu.1
    have hd := density_hasDerivAt g hg μ hgI hu0 y
    have hh := ((hd.mul ((hd.log (hpp u hu0 y).ne').sub_const (Real.log (q y)))).sub hd).add_const (q y)
    convert hh using 1
    · rfl
    · simp only [v, p, logRatio]
      field_simp [(hpp u hu0 y).ne']
      ring
  have hc (u : ℝ) (hu : u ∈ S) : Continuous (entropyDensity (p u) q) := by
    have hu0 := ha.trans_le hu.1
    unfold entropyDensity logRatio
    exact (((hcP u hu0).mul (((hcP u hu0).log (fun y => (hpp u hu0 y).ne')).sub
      (hq.log (fun y => (hqp y).ne')))).sub (hcP u hu0)).add hq
  have hmeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (entropyDensity (p u) q) (volume : Measure E) :=
    Filter.mem_of_superset hS (fun _u hu => (hc _ hu).aestronglyMeasurable)
  have hvm : Measurable (v t) := by
    unfold v densityVelocity
    have hmk : Measurable (fun z : E × E => velocityKernel g t z.1 z.2) := by
      unfold velocityKernel kernel eulerMean
      fun_prop
    exact hmk.stronglyMeasurable.integral_prod_right'.measurable
  have hLog : Continuous (logRatio (p t) q) :=
    ((hcP t ht).log (fun y => (hpp t ht y).ne')).sub (hq.log (fun y => (hqp y).ne'))
  have hdm : AEStronglyMeasurable (fun y => v t y*logRatio (p t) q y) (volume : Measure E) :=
    (hvm.mul hLog.measurable).aestronglyMeasurable
  let D := fun y : E => (C*(A+B))*((1+‖y‖^2)*Real.exp (-η*‖y‖^2))
  have hDi : Integrable D (volume : Measure E) := (polynomial_gauss_integrable (E:=E) hη).const_mul _
  have hdom : ∀ᵐ y ∂(volume : Measure E), ∀ u ∈ S,
      ‖v u y*logRatio (p u) q y‖ ≤ D y := by
    refine Eventually.of_forall fun y u hu => ?_
    rw [norm_mul]
    exact (mul_le_mul (hGauss u hu y).2 (hlogR u hu y) (norm_nonneg _) (by positivity)).trans_eq (by unfold D; ring)
  have hdiff : ∀ᵐ y ∂(volume : Measure E), ∀ u ∈ S,
      HasDerivAt (fun s => entropyDensity (p s) q y) (v u y*logRatio (p u) q y) u :=
    Eventually.of_forall fun y u hu => hT u hu y
  have hx := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hmeas hEntI hdm hdom hDi hdiff).2
  have heq : (fun u => (klDiv (interpolationLaw g u μ) (densityLaw volume q)).toReal) =ᶠ[𝓝 t]
      (fun u => ∫ y, entropyDensity (p u) q y ∂(volume : Measure E)) :=
    Filter.mem_of_superset (Ioi_mem_nhds ht) (fun u hu => hEnt_eq u hu)
  exact hx.congr_of_eventuallyEq heq


end
end ColdStartV13.EulerMixtureDensity
