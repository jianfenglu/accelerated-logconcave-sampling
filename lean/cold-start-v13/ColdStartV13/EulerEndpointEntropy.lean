import ColdStartV13.EulerReferenceCorrection

/-!
# One-sided relative entropy at zero Euler time
-/

namespace ColdStartV13.EulerEndpointEntropy

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Metric InformationTheory
open ColdStartV13.EulerMixtureDensity ColdStartV13.ApproxLMCTransfer
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn ColdStartV13.ExactLMCMixing
open ColdStartV13.EulerReferenceCorrection
open scoped RealInnerProductSpace ENNReal NNReal ProbabilityTheory Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Probability normalization cancels the two mass terms in the finite
density expression for KL. -/
theorem normalized_density_kl_eq (ρ : Measure E) (p q : E → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hpp : ∀ y, 0 < p y) (hqp : ∀ y, 0 < q y)
    (hpI : Integrable p ρ) (hqI : Integrable q ρ) (hlogI : Integrable (fun y => p y*logRatio p q y) ρ)
    [IsProbabilityMeasure (densityLaw ρ p)] [IsProbabilityMeasure (densityLaw ρ q)] :
    klDiv (densityLaw ρ p) (densityLaw ρ q) ≠ ⊤ ∧
      (klDiv (densityLaw ρ p) (densityLaw ρ q)).toReal = ∫ y, p y*logRatio p q y ∂ρ := by
  have hmass (f : E → ℝ) (hf : Integrable f ρ) (hf0 : ∀ x, 0 ≤ f x)
      [IsProbabilityMeasure (densityLaw ρ f)] : (∫ x, f x ∂ρ) = 1 := by
    have h := measure_univ (μ:=densityLaw ρ f)
    unfold densityLaw at h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf0)] at h
    have he := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (integral_nonneg hf0),ENNReal.toReal_one] at he
  have hP := hmass p hpI (fun x => (hpp x).le)
  have hQ := hmass q hqI (fun x => (hqp x).le)
  refine ⟨klDiv_densityLaw_finite ρ p q hp hq hpp hqp hpI hqI ((hlogI.sub hpI).add hqI),?_⟩
  rw [klDiv_densityLaw ρ p q hp hq hpp hqp hpI hqI]
  change (∫ y, ((fun y => p y*logRatio p q y)-p+q) y ∂ρ) = _
  calc
    _ = (∫ y, p y*logRatio p q y-p y ∂ρ)+(∫ y, q y ∂ρ) := integral_add (hlogI.sub hpI) hqI
    _ = _ := by rw [integral_sub hlogI hpI,hP,hQ,sub_add_cancel]

omit [CompleteSpace E] in
theorem interpolation_density_integrable (g : E → E) (hg : Measurable g)
    (μ : Measure E) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (density g μ t) (volume : Measure E) := by
  have hMe : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
  have hμ : IsProbabilityMeasure (μ.map (eulerMean g t)) :=
    (Measure.isProbabilityMeasure_map_iff hMe.aemeasurable).mpr inferInstance
  rw [show density g μ t = HeatEquation.density (μ.map (eulerMean g t)) (2*t) by
    funext y; exact density_eq_heat g hg μ t y]
  exact HeatEquation.density_integrable_volume _ (by positivity)

omit [CompleteSpace E] in
/-- A quadratic log envelope is integrable against the actual Euler
density, using the Gaussian tail inherited from the exact iterates. -/
theorem euler_density_log_product (g : E → E) (hg : Measurable g)
    (hG1 : ∀ x, ‖g x‖ ≤ ‖x‖) (μ : Measure E) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    {t : ℝ} (ht : 0 < t) {f : E → ℝ} (hf : Continuous f) {B : ℝ}
    (_hB : 0 ≤ B) (hF : ∀ y, |f y| ≤ B*(1+‖y‖^2)) :
    Integrable (fun y => density g μ t y*f y) (volume : Measure E) := by
  obtain ⟨C,η,hC,hη,hGauss⟩ := density_velocity_gauss_envelope g hg hG1 μ hθ hM ht
    (le_rfl : t ≤ t)
  have ⟨hpc,hpp⟩ := density_contDiff_pos g hg μ ht
  have h := (polynomial_gauss_integrable (E:=E) hη).const_mul (C*B)
  refine h.mono' (hpc.continuous.mul hf).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hpp y).le,Real.norm_eq_abs]
  exact (mul_le_mul (hGauss t ⟨le_rfl,le_rfl⟩ y).1 (hF y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

omit [CompleteSpace E] in
/-- Uniform second-moment control near zero using the same Gaussian
step formula as for the full discretization. -/
theorem endpoint_second_moment (g : E → E) (hg : Measurable g) (hG1 : ∀ x, ‖g x‖ ≤ ‖x‖)
    (μ : Measure E) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hX : Integrable (fun x : E => ‖x‖^2) μ) :
    Integrable (fun y : E => ‖y‖^2) (interpolationLaw g t μ) ∧
    (∫ y, ‖y‖^2 ∂interpolationLaw g t μ) ≤
      4*(∫ x, ‖x‖^2 ∂μ)+2*(Module.finrank ℝ E : ℝ) := by
  have ha : Measurable (eulerMean g t) := by unfold eulerMean; fun_prop
  have hQ (x : E) : ‖eulerMean g t x‖^2 ≤ 4*‖x‖^2 := by
    have h := norm_sub_le x (t • g x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at h
    have hN : ‖eulerMean g t x‖ ≤ 2*‖x‖ := by
      change ‖x-t • g x‖ ≤ _
      have hG := mul_le_mul_of_nonneg_left (hG1 x) ht
      nlinarith only [h,hG,mul_le_mul_of_nonneg_right ht' (norm_nonneg x)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq (by ring)
  have hi : Integrable (fun x => ‖eulerMean g t x‖^2) μ := by
    refine (hX.const_mul 4).mono' ((continuous_norm.pow 2).measurable.comp ha).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hQ x
  have ⟨hY,hE⟩ := gaussianStep_second_moment μ ha (show 0 ≤ 2*t by positivity) hi
  refine ⟨hY,?_⟩
  change (∫ y, ‖y‖^2 ∂interpolationLaw g t μ) = _ at hE
  rw [hE]
  have hh := integral_mono hi (hX.const_mul 4) hQ
  rw [integral_const_mul] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2*(Module.finrank ℝ E : ℝ) by positivity)]

/-- Quantitative one-sided bound for true relative entropy. No limiting
entropy exchange, bounded-density initial law, or lower semicontinuity
premise is involved. -/
theorem euler_right_entropy_bound {W : E → ℝ} (hW : Differentiable ℝ W)
    (hC : StrongConvexOn univ 0 W) (hG : LipschitzWith 1 (gradient W))
    (hW0 : ∀ y, 0 ≤ W y) (hWq : ∀ y, W y ≤ ‖y‖^2/2)
    (hG1 : ∀ y, ‖gradient W y‖ ≤ ‖y‖)
    (hWI : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (μ : Measure E) [IsProbabilityMeasure μ] (hK0 : klDiv μ (gibbs W) ≠ ⊤)
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    (hX : Integrable (fun x : E => ‖x‖^2) μ)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) :
    let g := gradient W
    let b := 1-2*t
    let L := ((Real.sqrt b)⁻¹)^Module.finrank ℝ E
    let C := t/(4*b)
    let M₂ := 4*(∫ x, ‖x‖^2 ∂μ)+2*(Module.finrank ℝ E : ℝ)
    klDiv (interpolationLaw g t μ) (gibbs W) ≠ ⊤ ∧
    (klDiv (interpolationLaw g t μ) (gibbs W)).toReal ≤
      (klDiv μ (gibbs W)).toReal + (Real.log L + C*M₂) := by
  intro g b L C M₂
  let Z := partition W
  let π := gibbs W
  let p := density g μ t
  let r := density g π t
  let q := fun y => Real.exp (-W y)/Z
  let P := interpolationLaw g t μ
  let R := interpolationLaw g t π
  have hπ : IsProbabilityMeasure π := gibbs_probability hWI
  have hg := hG.continuous.measurable
  have hK := lmcStep_markov g hg t
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (lmcStep g t ∘ₘ μ))
  have hR : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (lmcStep g t ∘ₘ π))
  have hpeq : P = densityLaw volume p := law_eq_withDensity g hg μ ht
  have hreq : R = densityLaw volume r := law_eq_withDensity g hg π ht
  have hqeq : π = densityLaw volume q := rfl
  let : IsProbabilityMeasure (densityLaw (volume : Measure E) p) := hpeq ▸ hP
  let : IsProbabilityMeasure (densityLaw (volume : Measure E) r) := hreq ▸ hR
  let : IsProbabilityMeasure (densityLaw (volume : Measure E) q) := hqeq ▸ hπ
  have hZ : 0 < Z := partition_pos hW.continuous hWI
  have hb : 0 < b := by unfold b; linarith
  have hL : 0 < L := by unfold L; positivity
  have hC0 : 0 ≤ C := by unfold C; positivity
  have ⟨hpC,hpp⟩ := density_contDiff_pos g hg μ ht
  have ⟨hrC,hrp⟩ := density_contDiff_pos g hg π ht
  have hqC : Continuous q := hW.continuous.neg.rexp.div_const _
  have hqp (y : E) : 0 < q y := div_pos (Real.exp_pos _) hZ
  have hqI : Integrable q (volume : Measure E) := hWI.div_const _
  have hpI := interpolation_density_integrable g hg μ ht
  have hrI := interpolation_density_integrable g hg π ht
  have hqb (y : E) : Real.log (q y) = -W y-Real.log Z := by
    unfold q
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp]
  let B := 1+|Real.log Z|
  have hB : 0 ≤ B := by unfold B; positivity
  have hqB (y : E) : |Real.log (q y)| ≤ B*(1+‖y‖^2) := by
    rw [hqb]
    have h := abs_sub (-W y) (Real.log Z)
    rw [abs_neg,abs_of_nonneg (hW0 y)] at h
    refine h.trans ?_
    unfold B
    nlinarith only [hWq y,sq_nonneg ‖y‖,mul_nonneg (abs_nonneg (Real.log Z)) (sq_nonneg ‖y‖)]
  obtain ⟨A,hA,hpB⟩ := log_density_quadratic_on g hg hG1 μ ht (le_rfl : t ≤ t)
  obtain ⟨D,hD,hrB⟩ := log_density_quadratic_on g hg hG1 π ht (le_rfl : t ≤ t)
  have hIqr : Integrable (fun y => p y*logRatio r q y) (volume : Measure E) := by
    apply euler_density_log_product g hg hG1 μ hθ hM ht
      ((hrC.continuous.log (fun y => (hrp y).ne')).sub (hqC.log (fun y => (hqp y).ne')))
      (add_nonneg hD hB)
    intro y
    exact (abs_sub _ _).trans ((add_le_add (hrB t ⟨le_rfl,le_rfl⟩ y) (hqB y)).trans_eq (by ring))
  have hIpq : Integrable (fun y => p y*logRatio p q y) (volume : Measure E) := by
    apply euler_density_log_product g hg hG1 μ hθ hM ht
      ((hpC.continuous.log (fun y => (hpp y).ne')).sub (hqC.log (fun y => (hqp y).ne')))
      (add_nonneg hA hB)
    intro y
    exact (abs_sub _ _).trans ((add_le_add (hpB t ⟨le_rfl,le_rfl⟩ y) (hqB y)).trans_eq (by ring))
  have hIpr : Integrable (fun y => p y*logRatio p r y) (volume : Measure E) := by
    apply euler_density_log_product g hg hG1 μ hθ hM ht
      ((hpC.continuous.log (fun y => (hpp y).ne')).sub (hrC.continuous.log (fun y => (hrp y).ne')))
      (add_nonneg hA hD)
    intro y
    exact (abs_sub _ _).trans ((add_le_add (hpB t ⟨le_rfl,le_rfl⟩ y) (hrB t ⟨le_rfl,le_rfl⟩ y)).trans_eq (by ring))
  have ⟨hfin,hreal⟩ := normalized_density_kl_eq volume p q hpC.continuous hqC hpp hqp hpI hqI hIpq
  have ⟨_,hreal'⟩ := normalized_density_kl_eq volume p r hpC.continuous hrC.continuous hpp hrp hpI hrI hIpr
  change klDiv P π ≠ ⊤ ∧ (klDiv P π).toReal ≤ (klDiv μ π).toReal + (Real.log L+C*M₂)
  have hfin' : klDiv P π ≠ ⊤ := by rwa [hpeq,hqeq]
  refine ⟨hfin',?_⟩
  have hrealPQ : (klDiv P π).toReal = ∫ y, p y*logRatio p q y ∂(volume : Measure E) := by
    rw [hpeq,hqeq]; exact hreal
  rw [hrealPQ]
  have hsplit : (∫ y, p y*logRatio p q y ∂(volume : Measure E)) =
      (∫ y, p y*logRatio p r y ∂(volume : Measure E))+
      (∫ y, p y*logRatio r q y ∂(volume : Measure E)) := by
    rw [← integral_add hIpr hIqr]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by unfold logRatio; ring
  rw [hsplit]
  have hDP := klDiv_comp_right_le (μ:=μ) (ν:=π) (lmcStep g t)
  change klDiv P R ≤ klDiv μ π at hDP
  have hdp := ENNReal.toReal_mono hK0 hDP
  rw [hpeq,hreq,hreal'] at hdp
  have ⟨hY,hMom⟩ := endpoint_second_moment g hg hG1 μ ht.le (by linarith) hX
  have hLogRatio (y : E) : logRatio r q y ≤ Real.log L+C*‖y‖^2 := by
    have hu := euler_reference_density_upper hW hC hG hWI ht ht' y
    change r y ≤ L*Real.exp (C*‖g y‖^2)*q y at hu
    have hh := Real.log_le_log (hrp y) hu
    rw [Real.log_mul (mul_pos hL (Real.exp_pos _)).ne' (hqp y).ne',
      Real.log_mul hL.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    have hgy := pow_le_pow_left₀ (norm_nonneg _) (hG1 y) 2
    unfold logRatio
    linarith only [hh,mul_le_mul_of_nonneg_left hgy hC0]
  have hY' (f : E → ℝ) :
      Integrable f P ↔ Integrable (fun y => p y*f y) (volume : Measure E) := by
    rw [hpeq,densityLaw,integrable_withDensity_iff hpC.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hEq : (fun y => f y*(ENNReal.ofReal (p y)).toReal) = fun y => p y*f y := by
      funext y
      rw [ENNReal.toReal_ofReal (hpp y).le,mul_comm]
    rw [hEq]
  have hJ := (integrable_const (μ:=P) (Real.log L)).add (hY.const_mul C)
  have hBup : Integrable (fun y => p y*(Real.log L+C*‖y‖^2)) (volume : Measure E) :=
    (hY' _).1 hJ
  have hle := integral_mono hIqr hBup (fun y => mul_le_mul_of_nonneg_left (hLogRatio y) (hpp y).le)
  have hsInt (f : E → ℝ) :
      (∫ y, f y ∂P) = ∫ y, p y*f y ∂(volume : Measure E) := by
    rw [hpeq,densityLaw,integral_withDensity_eq_integral_toReal_smul
      hpC.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      change (ENNReal.ofReal (p y)).toReal • f y = p y*f y
      rw [ENNReal.toReal_ofReal (hpp y).le,smul_eq_mul])
  rw [← hsInt (fun y => Real.log L+C*‖y‖^2)] at hle
  have hsplit' : (∫ y, Real.log L+C*‖y‖^2 ∂P) = Real.log L+C*(∫ y, ‖y‖^2 ∂P) := by
    calc
      _ = (∫ y, Real.log L ∂P)+(∫ y, C*‖y‖^2 ∂P) :=
        integral_add (integrable_const (μ:=P) (Real.log L)) (hY.const_mul C)
      _ = _ := by rw [integral_const,integral_const_mul,probReal_univ,one_smul]
  rw [hsplit'] at hle
  nlinarith only [hdp,hle,mul_le_mul_of_nonneg_left hMom hC0]

end
end ColdStartV13.EulerEndpointEntropy
