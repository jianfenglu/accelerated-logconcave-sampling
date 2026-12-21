import ColdStartV13.ExactLMCMixing
import ColdStartV13.HeatLawSemigroup
import ColdStartV13.ModerateDecoderGaussian

/-!
# Cold comparison initialization: actual Gaussian law and entropy

The initial state is the product of independent standard Gaussians.
The density comparison below is obtained by completing the square after
one unit of heat applied to the actual prior. It needs no `C²` prior.
-/
namespace ColdStartV13.ModerateInitializationEntropy

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.ExactLMCMixing ColdStartV13.GibbsCurvature
open ColdStartV13.HeatEquation ColdStartV13.HeatTail
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (E × E) :=
  (stdGaussian E).prod (stdGaussian E)

def J (F : E → ℝ) (x : E) : ℝ := -Real.log (density (gibbs F) 1 x)

omit [BorelSpace E] in
theorem observation_eq_heat (p : Measure E) [IsProbabilityMeasure p] :
    ModerateDecoderGaussian.observation p = heatLaw p 1 := by
  simp only [ModerateDecoderGaussian.observation, ModerateDecoderGaussian.smooth,
    heatLaw, Real.sqrt_one]

omit [FiniteDimensional ℝ E] in
theorem unitDensity_le_prefactor (p : Measure E) [IsProbabilityMeasure p] (x : E) :
    density p 1 x ≤ prefactor E 1 := by
  have hw (z : E) : weight 1 x z ≤ 1 := by
    unfold weight
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hC : Continuous (weight 1 x) := by unfold weight; fun_prop
  have hi := (integrable_const (μ:=p) (1:ℝ)).mono' hC.aestronglyMeasurable
    (Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ weight 1 x z from (Real.exp_pos _).le)]
      exact hw z))
  have hN := integral_mono hi (integrable_const (1:ℝ)) hw
  have hp : 0 ≤ prefactor E 1 := by unfold prefactor; positivity
  unfold density normalizer
  calc
    _ ≤ prefactor E 1 * (∫ _ : E, (1:ℝ) ∂p) := mul_le_mul_of_nonneg_left hN hp
    _ = _ := by simp

theorem heat_potential_density {F : E → ℝ}
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E)) :
    let p := density (gibbs F) 1
    Integrable p (volume : Measure E) ∧ partition (J F) = 1 ∧ heatLaw (gibbs F) 1 = gibbs (J F) := by
  intro p
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  have hp : Continuous p := (gaussian_density_contDiff_pos (gibbs F) one_pos).1.continuous
  have hpp : ∀ x, 0 < p x := (gaussian_density_contDiff_pos (gibbs F) one_pos).2
  have hD := gaussian_observation_density (gibbs F) (v:=1) one_pos
  change heatLaw (gibbs F) 1 = volume.withDensity (fun x => ENNReal.ofReal (p x)) at hD
  have hQ : IsProbabilityMeasure (heatLaw (gibbs F) 1) := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hmass : (∫⁻ x, ENNReal.ofReal (p x) ∂volume) = 1 := by
    have hh := hQ.measure_univ
    rwa [hD,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hh
  have hi : Integrable p volume := (lintegral_ofReal_ne_top_iff_integrable
    hp.aestronglyMeasurable (Eventually.of_forall fun x => (hpp x).le)).1
    (by rw [hmass]; exact ENNReal.one_ne_top)
  have eq : (fun x => Real.exp (-(J F x))) = p := by
    funext x
    change Real.exp (-(-Real.log (p x))) = p x
    rw [neg_neg,Real.exp_log (hpp x)]
  have hp1 : (∫ x, p x ∂volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hpp x).le)] at hmass
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun x => (hpp x).le),
      ENNReal.toReal_one] using congrArg ENNReal.toReal hmass
  have hJZ : partition (J F) = 1 := by unfold partition; rw [eq,hp1]
  refine ⟨hi,hJZ,?_⟩
  rw [hD,gibbs,Measure.tilted,eq,hp1]
  simp only [div_one]
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (congr_fun eq x).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussian_complete_square {a : ℝ} (ha : 0 < a) (x z : E) :
    quadratic a z + ‖z-x‖^2/2 = quadratic (1+a) (z-(1+a)⁻¹ • x) +
       (a/(1+a))*‖x‖^2/2 := by
  have hp : 0 < 1+a := by linarith
  simp only [quadratic,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),mul_pow]
  field_simp [hp.ne']
  ring

theorem heat_quadratic_lower {F : E → ℝ} (hF : Continuous F)
    {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hlo : ∀ x, quadratic α x ≤ F x) (hhi : ∀ x, F x ≤ quadratic a x) (x : E) :
    prefactor E 1 *
        (partition (quadratic (E:=E) (1+a)) / partition (quadratic (E:=E) α)) *
        Real.exp (-((a/(1+a))*‖x‖^2/2)) ≤ density (gibbs F) 1 x := by
  have hi : Integrable (fun z => Real.exp (-F z)) (volume : Measure E) :=
    (quadratic_integrable hα).mono' hF.neg.rexp.aestronglyMeasurable <|
      Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
        exact neg_le_neg (hlo z)
  have hz : 0 < partition F := partition_pos hF hi
  have hZle : partition F ≤ partition (quadratic (E:=E) α) :=
    integral_mono hi (quadratic_integrable hα) (fun z => Real.exp_le_exp.mpr (neg_le_neg (hlo z)))
  have hp : 0 < 1+a := by linarith
  let R : ℝ := (a/(1+a))*‖x‖^2/2
  let v := (1+a)⁻¹ • x
  let g : E → ℝ := fun z => Real.exp (-quadratic (1+a) z)
  have hmp : MeasurePreserving (fun z : E => z-v) (volume : Measure E) volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E) (-v)
  have hG : Integrable (fun z : E => Real.exp (-R)*g (z-v)) (volume : Measure E) :=
    (hmp.integrable_comp_of_integrable (quadratic_integrable hp)).const_mul _
  have hG' : Integrable (fun z : E => Real.exp (-F z)*weight 1 x z) (volume : Measure E) := by
    apply hi.mono' (by unfold weight; fun_prop)
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by unfold weight; positivity)]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
    unfold weight
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  have hpoint (z : E) : Real.exp (-R)*g (z-v) ≤ Real.exp (-F z)*weight 1 x z := by
    simp only [g, weight, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := gaussian_complete_square ha x z
    change quadratic a z + ‖z-x‖^2/2 = quadratic (1+a) (z-v) + R at hh
    linarith only [hh,hhi z]
  have hlow := integral_mono hG hG' hpoint
  have hemb : MeasurableEmbedding (fun z : E => z-v) := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using (MeasurableEquiv.addRight (-v)).measurableEmbedding
  rw [integral_const_mul, hmp.integral_comp hemb g] at hlow
  change Real.exp (-R)*partition (quadratic (E:=E) (1+a)) ≤ _ at hlow
  have hpref : 0 ≤ prefactor E 1 := by unfold prefactor; positivity
  let u : ℝ := Real.exp (-R)*partition (quadratic (E:=E) (1+a))
  have hu : 0 ≤ u := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ => Real.exp_nonneg _)
  have hZα : 0 < partition (quadratic (E:=E) α) := hz.trans_le hZle
  have hh : u / partition (quadratic (E:=E) α) ≤
      (∫ z, Real.exp (-F z)*weight 1 x z ∂volume) / partition F :=
    (div_le_div_of_nonneg_left hu hz hZle).trans (div_le_div_of_nonneg_right hlow hz.le)
  unfold density normalizer gibbs
  rw [integral_tilted]
  change prefactor E 1 * (partition (quadratic (E:=E) (1+a)) /
    partition (quadratic (E:=E) α)) * Real.exp (-R) ≤
      prefactor E 1 * ∫ z, (Real.exp (-F z) / partition F) • weight 1 x z ∂volume
  simp only [smul_eq_mul]
  have heq (z : E) : (Real.exp (-F z) / partition F)*weight 1 x z =
      (Real.exp (-F z)*weight 1 x z)/partition F := by ring
  simp_rw [heq,integral_div]
  convert mul_le_mul_of_nonneg_left hh hpref using 1
  dsimp only [u]
  ring

/-- Exact initial entropy budget on the normalized `a/κ` and `a`
quadratic sandwich. The canonical heat-smoothed probability is used. -/
theorem initial_position_entropy {F : E → ℝ} (hF : Continuous F)
    {a κ : ℝ} (ha : 0 < a) (hκ : 1 ≤ κ)
    (hlo : ∀ x, quadratic (a/κ) x ≤ F x) (hhi : ∀ x, F x ≤ quadratic a x) :
    klDiv (stdGaussian E) (heatLaw (gibbs F) 1) ≤ ENNReal.ofReal
      (((Module.finrank ℝ E:ℝ)/2)*Real.log (κ*(1+a⁻¹))) := by
  let Q := quadratic (E:=E) 1
  let p := density (gibbs F) 1
  have hk : 0 < κ := by linarith
  have hα : 0 < a/κ := div_pos ha hk
  have hpA : 0 < 1+a := by linarith
  have hi : Integrable (fun z => Real.exp (-F z)) (volume : Measure E) :=
    (quadratic_integrable hα).mono' hF.neg.rexp.aestronglyMeasurable <|
      Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
        exact neg_le_neg (hlo z)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  have hp : ∀ x, 0 < p x := (gaussian_density_contDiff_pos (gibbs F) one_pos).2
  have hC : Continuous p := (gaussian_density_contDiff_pos (gibbs F) one_pos).1.continuous
  obtain ⟨hpI,hJZ,hJ⟩ := heat_potential_density hi
  have hJexp : Integrable (fun x => Real.exp (-J F x)) (volume : Measure E) := by
    convert hpI using 1
    funext x
    change Real.exp (-(-Real.log (p x))) = p x
    rw [neg_neg,Real.exp_log (hp x)]
  have hQC : Continuous Q := by unfold Q quadratic; fun_prop
  have hr : llr (gibbs Q) (gibbs (J F)) =ᵐ[gibbs Q] HeatPosteriorUpper.gibbsLogRatio Q (J F) :=
    HeatPosteriorUpper.gibbsLogRatio_ae Q (J F) hQC (quadratic_integrable one_pos) hJexp
  have hAC : gibbs Q ≪ gibbs (J F) :=
    (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hJexp)
  have hQpos : 0 < partition Q := partition_pos hQC (quadratic_integrable one_pos)
  have hpre : 0 < prefactor E 1 := by unfold prefactor; positivity
  have hNorm : prefactor E 1 * partition Q = 1 := by
    simpa only [inv_one, prefactor, gaussPrefactor] using (quadratic_normalizer (E:=E) (m:=1) one_pos)
  have hlpre : Real.log (prefactor E 1) + Real.log (partition Q) = 0 := by
    rw [← Real.log_mul hpre.ne' hQpos.ne',hNorm,Real.log_one]
  let C := Real.log (partition (quadratic (E:=E) (a/κ))) -
    Real.log (partition (quadratic (E:=E) (1+a)))
  let L := HeatPosteriorUpper.gibbsLogRatio Q (J F)
  have hZp : 0 < partition (quadratic (E:=E) (a/κ)) :=
    partition_pos (by unfold quadratic; fun_prop) (quadratic_integrable hα)
  have hZm : 0 < partition (quadratic (E:=E) (1+a)) :=
    partition_pos (by unfold quadratic; fun_prop) (quadratic_integrable hpA)
  have hlow (x : E) : -Q x ≤ L x := by
    have hh := Real.strictMonoOn_log.monotoneOn (hp x) hpre (unitDensity_le_prefactor (gibbs F) x)
    change -Q x ≤ -Real.log (p x)-Q x + (Real.log (partition (J F))-Real.log (partition Q))
    rw [hJZ,Real.log_one]
    linarith only [hh,hlpre]
  have hupp (x : E) : L x ≤ C := by
    let R := (a/(1+a))*‖x‖^2/2
    have hA : 0 < prefactor E 1*(partition (quadratic (E:=E) (1+a)) /
        partition (quadratic (E:=E) (a/κ)))*Real.exp (-R) := by positivity
    have hh := Real.strictMonoOn_log.monotoneOn hA (hp x)
      (heat_quadratic_lower hF ha hα hlo hhi x)
    rw [Real.log_mul (mul_pos hpre (div_pos hZm hZp)).ne' (Real.exp_pos _).ne',
      Real.log_mul hpre.ne' (div_pos hZm hZp).ne', Real.log_div hZm.ne' hZp.ne',
      Real.log_exp] at hh
    have hQR : R ≤ Q x := by
      unfold R Q quadratic
      have hh' : a/(1+a) ≤ 1 := (div_le_one hpA).2 (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg ‖x‖)]
    change -Real.log (p x)-Q x + (Real.log (partition (J F))-Real.log (partition Q)) ≤ C
    rw [hJZ,Real.log_one]
    unfold C
    linarith only [hh,hlpre,hQR]
  let : IsProbabilityMeasure (gibbs Q) := gibbs_probability (quadratic_integrable one_pos)
  let : IsProbabilityMeasure (gibbs (J F)) := gibbs_probability hJexp
  have hQI : Integrable Q (gibbs Q) := by
    rw [← gaussian_eq_gibbs_quadratic]
    exact (ApproxLMCTransfer.stdGaussian_squared_norm (E:=E)).1.const_mul (1/2)
  have hLC : Continuous L := by
    unfold L HeatPosteriorUpper.gibbsLogRatio J
    exact ((hC.log (fun x => (hp x).ne')).neg.sub hQC).add continuous_const
  have hLI : Integrable L (gibbs Q) := by
    apply (hQI.add (integrable_const |C|)).mono' hLC.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    change |L x| ≤ Q x + |C|
    have hQn : 0 ≤ Q x := by unfold Q quadratic; positivity
    exact abs_le.mpr ⟨by linarith only [hlow x,abs_nonneg C],
      by linarith only [hupp x,le_abs_self C,hQn]⟩
  have hKL := klDiv_of_ac_of_integrable hAC (hLI.congr hr.symm)
  rw [integral_congr_ae hr,probReal_univ,probReal_univ,add_sub_cancel_right] at hKL
  have hCL : (∫ x, L x ∂gibbs Q) ≤ C := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hLI (integrable_const C) hupp
  have hCE : C = ((Module.finrank ℝ E:ℝ)/2)*Real.log (κ*(1+a⁻¹)) := by
    unfold C
    rw [quadratic_partition hα,quadratic_partition hpA,Real.log_pow,Real.log_pow,
      Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)]
    rw [← mul_sub, ← sub_div, ← Real.log_div
      (show 2*Real.pi*(a/κ)⁻¹ ≠ 0 by positivity)
      (show 2*Real.pi*(1+a)⁻¹ ≠ 0 by positivity)]
    have hrat : (2*Real.pi*(a/κ)⁻¹)/(2*Real.pi*(1+a)⁻¹) = κ*(1+a⁻¹) := by
      field_simp [ha.ne',hk.ne',hpA.ne',Real.pi_ne_zero]
      ring
    rw [hrat]
    ring
  rw [gaussian_eq_gibbs_quadratic,hJ,hKL,← hCE]
  exact ENNReal.ofReal_le_ofReal hCL

theorem initial_phase_entropy {F : E → ℝ} (hF : Continuous F)
    {a κ : ℝ} (ha : 0 < a) (hκ : 1 ≤ κ)
    (hlo : ∀ x, quadratic (a/κ) x ≤ F x) (hhi : ∀ x, F x ≤ quadratic a x) :
    let π := gibbs F
    let μ := heatLaw π 1
    klDiv (law E) (μ.prod (stdGaussian E)) = klDiv (stdGaussian E) μ ∧
    klDiv (law E) (μ.prod (stdGaussian E)) ≤ ENNReal.ofReal
      (((Module.finrank ℝ E:ℝ)/2)*Real.log (κ*(1+a⁻¹))) := by
  intro π μ
  have hα : 0 < a/κ := div_pos ha (by linarith)
  have hi : Integrable (fun z => Real.exp (-F z)) (volume : Measure E) :=
    (quadratic_integrable hα).mono' hF.neg.rexp.aestronglyMeasurable <|
      Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
        exact neg_le_neg (hlo z)
  let : IsProbabilityMeasure π := gibbs_probability hi
  let : IsProbabilityMeasure μ := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hEq : klDiv (law E) (μ.prod (stdGaussian E)) = klDiv (stdGaussian E) μ := by
    rw [law,← Measure.compProd_const,← Measure.compProd_const,klDiv_compProd_left]
  exact ⟨hEq,hEq.trans_le (initial_position_entropy hF ha hκ hlo hhi)⟩

end
end ColdStartV13.ModerateInitializationEntropy
