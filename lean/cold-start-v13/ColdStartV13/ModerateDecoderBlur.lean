import ColdStartV13.ModerateDecoderGaussian
import ColdStartV13.ModerateDecoderTaylor
import ColdStartV13.ConvexGibbsSecondMoment

/-!
# Gibbs bias of the terminal Gaussian blur

The KL calculation keeps the Gaussian shift as an auxiliary coordinate.
Centering that Gaussian cancels the first-order Taylor term directly.
No score integration by parts or additional C² hypothesis is needed.
-/

namespace ColdStartV13.ModerateDecoderBlur

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open ColdStartV13.ApproxLMCTransfer ColdStartV13.TVTransfer ColdStartV13.GibbsCurvature
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateDecoderTaylor
open ColdStartV13.ConvexGibbsSecondMoment
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
def shiftShear (s : ℝ) : E × E ≃ᵐ E × E where
  toFun p := (p.1,s • p.1+p.2)
  invFun p := (p.1,p.2-s • p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : E×E => (p.1,s • p.1+p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : E×E => (p.1,p.2-s • p.1))
    fun_prop

omit [CompleteSpace E] in
theorem shiftShear_haar (s : ℝ) :
    (((stdGaussian E).prod (volume : Measure E)).map (shiftShear s)) =
      (stdGaussian E).prod volume := by
  have h := MeasurePreserving.skew_product (g := fun x z : E => s • x+z)
    (MeasurePreserving.id (stdGaussian E)) (by fun_prop)
    (Eventually.of_forall fun x => Measure.IsAddLeftInvariant.map_add_left_eq_self
      (μ := (volume : Measure E)) (s • x))
  exact h.map_eq

omit [CompleteSpace E] in
theorem translated_joint_density (V : E → ℝ) (hV : Continuous V) (s : ℝ) :
    (((stdGaussian E).prod (gibbs V)).map (shiftShear s)) =
      ((stdGaussian E).prod (volume : Measure E)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (-V (p.2-s • p.1))/partition V)) := by
  let f := fun z : E => ENNReal.ofReal (Real.exp (-V z)/partition V)
  have hf : Measurable f := by unfold f; fun_prop
  change (((stdGaussian E).prod ((volume : Measure E).withDensity f)).map (shiftShear s)) = _
  rw [prod_withDensity_right hf,measurableEquiv_map_withDensity (shiftShear s) _ (by fun_prop),
    shiftShear_haar]
  rfl

omit [CompleteSpace E] in
theorem translated_joint_likelihood (V : E → ℝ) (hV : Continuous V) (s : ℝ) :
    (((stdGaussian E).prod (gibbs V)).map (shiftShear s)) =
      ((stdGaussian E).prod (gibbs V)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (V p.2-V (p.2-s • p.1)))) := by
  rw [translated_joint_density V hV s]
  let f := fun z : E => ENNReal.ofReal (Real.exp (-V z)/partition V)
  have hf : Measurable f := by unfold f; fun_prop
  change _ = (((stdGaussian E).prod ((volume : Measure E).withDensity f))).withDensity _
  rw [prod_withDensity_right hf,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext w
  have hZ : 0 ≤ partition V := integral_nonneg (fun z => Real.exp_nonneg _)
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

omit [CompleteSpace E] in
theorem smooth_is_joint_snd (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) :
    smooth μ s = (((stdGaussian E).prod μ).map (shiftShear s)).snd := by
  unfold smooth Measure.snd
  rw [Measure.map_map measurable_snd (shiftShear s).measurable]
  have h := Measure.prod_swap (μ:=μ) (ν:=stdGaussian E)
  rw [← h,Measure.map_map (measurable_snd.comp (shiftShear s).measurable) measurable_swap]
  congr 1
  funext w
  change w.1+s • w.2 = s • w.2+w.1
  abel

theorem gradient_integrable_of_position {V : E → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] {L : ℝ≥0} (hL : LipschitzWith L (gradient V))
    (hI : Integrable (fun x : E => x) μ) : Integrable (gradient V) μ := by
  refine ((hI.norm.const_mul (L:ℝ)).add (integrable_const ‖gradient V 0‖)).mono'
    hL.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h := hL.dist_le_mul x 0
  rw [dist_eq_norm,dist_eq_norm,sub_zero] at h
  have haux := norm_add_le (gradient V x-gradient V 0) (gradient V 0)
  rw [sub_add_cancel] at haux
  exact haux.trans (add_le_add h le_rfl)

theorem gradient_integrable_of_gibbs {V : E → ℝ} (hV : Continuous V)
    (hconv : ConvexOn ℝ univ V) {L : ℝ≥0} (hL : LipschitzWith L (gradient V))
    (hI : Integrable (fun x => Real.exp (-V x)) (volume : Measure E)) :
    Integrable (gradient V) (gibbs V) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hI
  have h2 := convex_gibbs_second_moment hV hconv hI
  exact gradient_integrable_of_position hL ((h2.mono_exponent (by norm_num)).integrable le_rfl)

omit [CompleteSpace E] in
theorem cross_gauss_zero {μ : Measure E} [IsProbabilityMeasure μ] {g : E → E}
    (hgm : Measurable g) (hg : Integrable g μ) :
    Integrable (fun w : E × E => inner ℝ (g w.2) w.1) ((stdGaussian E).prod μ) ∧
      (∫ w : E × E, inner ℝ (g w.2) w.1 ∂((stdGaussian E).prod μ)) = 0 := by
  have hz : Integrable (fun z : E => z) (stdGaussian E) := IsGaussian.integrable_id
  have hi : Integrable (fun w : E × E => inner ℝ (g w.1) w.2) (μ.prod (stdGaussian E)) :=
    hg.op_fst_snd (by fun_prop) ⟨1, by intro x y; simpa using abs_real_inner_le_norm x y⟩ hz
  have hmeq := Measure.prod_swap (μ:=μ) (ν:=stdGaussian E)
  have hm : AEStronglyMeasurable (fun w : E×E => inner ℝ (g w.2) w.1) ((stdGaussian E).prod μ) := by
    exact (show Measurable (fun w : E×E => inner ℝ (g w.2) w.1) by fun_prop).aestronglyMeasurable
  have hia : Integrable (fun w : E × E => inner ℝ (g w.2) w.1) ((stdGaussian E).prod μ) := by
    rw [← hmeq]
    exact (integrable_map_measure (hmeq.symm ▸ hm) measurable_swap.aemeasurable).mpr hi
  refine ⟨hia, ?_⟩
  rw [← hmeq,integral_map measurable_swap.aemeasurable (hmeq.symm ▸ hm)]
  change (∫ w : E × E, inner ℝ (g w.1) w.2 ∂(μ.prod (stdGaussian E))) = 0
  rw [integral_prod _ hi]
  have h0 (x : E) : (∫ z : E, inner ℝ (g x) z ∂stdGaussian E) = 0 := by
    change (∫ z : E, (innerSL ℝ (g x)) z ∂stdGaussian E) = 0
    rw [(innerSL ℝ (g x)).integral_comp_comm hz]
    simp [integral_id_stdGaussian]
  simp only [h0,integral_zero]

theorem blur_gibbs_tv {V : E → ℝ} (hV : Differentiable ℝ V)
    (hVI : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {L : ℝ≥0} (hL : LipschitzWith L (gradient V))
    (hg : Integrable (gradient V) (gibbs V)) {s : ℝ} (hs : 0 ≤ s) :
    eventTV (smooth (gibbs V) s) (gibbs V) ≤ s*Real.sqrt ((L:ℝ)*Module.finrank ℝ E)/2 := by
  let μ := gibbs V
  let B := (stdGaussian E).prod μ
  let A := B.map (shiftShear s)
  let l := fun w : E×E => V w.2-V (w.2-s • w.1)
  let : IsProbabilityMeasure μ := gibbs_probability hVI
  let : IsProbabilityMeasure B := inferInstance
  let : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff (shiftShear s).measurable.aemeasurable).mpr inferInstance
  have hll : Measurable l := by
    have hv := hV.continuous.measurable
    unfold l
    fun_prop
  have hAB : A = B.withDensity (fun w => ENNReal.ofReal (Real.exp (l w))) :=
    translated_joint_likelihood V hV.continuous s
  have hab : A ≪ B := by rw [hAB]; exact withDensity_absolutelyContinuous _ _
  have hr : A.rnDeriv B =ᵐ[B] fun w => ENNReal.ofReal (Real.exp (l w)) := by
    rw [hAB]; exact Measure.rnDeriv_withDensity _ hll.exp.ennreal_ofReal
  have hlog : llr A B =ᵐ[A] l := by
    filter_upwards [hab.ae_eq hr] with w hw
    simp only [llr,hw,ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp]
  let cross := fun w : E × E => s*inner ℝ (gradient V w.2) w.1
  let rem := fun w : E × E => (L:ℝ)/2*s^2*‖w.1‖^2
  have hc0 := cross_gauss_zero hL.continuous.measurable hg
  have hc : Integrable cross B := hc0.1.const_mul _
  have hci : (∫ w, cross w ∂B) = 0 := by unfold cross B; rw [integral_const_mul,hc0.2,mul_zero]
  obtain ⟨hzI,hzi⟩ := stdGaussian_squared_norm (E:=E)
  have hrem : Integrable rem B := (hzI.comp_fst μ).const_mul _
  have hbound (w : E×E) : |l (shiftShear s w)-cross w| ≤ rem w := by
    have h := smooth_taylor_abs hV hL w.2 (s • w.1)
    change |V (s • w.1+w.2)-V (s • w.1+w.2-s • w.1)-s*inner ℝ (gradient V w.2) w.1| ≤ _
    rw [add_sub_cancel_left,add_comm (s • w.1) w.2]
    simpa only [rem,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hs,mul_pow,mul_assoc] using h
  have hI : Integrable (fun w => l (shiftShear s w)) B := by
    refine (hc.norm.add hrem).mono' (hll.comp (shiftShear s).measurable).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    change ‖l (shiftShear s w)‖ ≤ ‖cross w‖+rem w
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ = |(l (shiftShear s w)-cross w)+cross w| := by rw [sub_add_cancel]
      _ ≤ rem w+|cross w| := (abs_add_le _ _).trans (add_le_add (hbound w) le_rfl)
      _ = _ := by ring
  have hiL : Integrable l A :=
    (integrable_map_measure hll.aestronglyMeasurable (shiftShear s).measurable.aemeasurable).mpr hI
  have hKL0 : klDiv A B = ENNReal.ofReal (∫ w, l w ∂A) := by
    rw [klDiv_of_ac_of_integrable hab (hiL.congr hlog.symm),integral_congr_ae hlog]
    simp
  have hRemInt : (∫ w, rem w ∂B) = (L:ℝ)/2*s^2*Module.finrank ℝ E := by
    unfold rem B
    have hh : (∫ w : E×E, ‖w.1‖^2 ∂((stdGaussian E).prod μ)) =
      (∫ x : E, ‖x‖^2 ∂stdGaussian E) := by
      simpa using integral_fun_fst (μ:=stdGaussian E) (ν:=μ) (fun x : E => ‖x‖^2)
    rw [integral_const_mul,hh,hzi]
  have hKL : klDiv A B ≤ ENNReal.ofReal ((L:ℝ)/2*s^2*Module.finrank ℝ E) := by
    rw [hKL0,show A = B.map (shiftShear s) from rfl,
      integral_map (shiftShear s).measurable.aemeasurable hll.aestronglyMeasurable]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono hI (hc.add hrem) fun w => ?_).trans_eq ?_
    · change l (shiftShear s w) ≤ cross w+rem w
      linarith only [(abs_le.mp (hbound w)).2]
    · change (∫ w, cross w+rem w ∂B) = _
      rw [integral_add hc hrem,hci,zero_add,hRemInt]
  have ht := eventTV_le_sqrt_of_klDiv_le (by positivity) hKL
  rw [smooth_is_joint_snd μ s]
  change eventTV A.snd μ ≤ _
  rw [show μ = B.snd by simp [B]]
  refine ((eventTV_map_le Prod.snd measurable_snd A B).trans ht).trans_eq ?_
  rw [show (L:ℝ)/2*s^2*Module.finrank ℝ E/2 =
    (s/2)^2*((L:ℝ)*Module.finrank ℝ E) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ s/2)]
  ring

end
end ColdStartV13.ModerateDecoderBlur
