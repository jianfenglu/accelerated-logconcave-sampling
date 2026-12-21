import ColdStartV13.FisherZeroGibbs

/-!
# Entropy and moments of positive bounded Gibbs density weights

This is the exact bridge from the Gibbs-pair relative log-Sobolev
theorem to ordinary test-function entropy. The tilted law is literal
normalization of the specified density weight; KL finiteness and
moment requirements are discharged for bounded positive weights.
-/

namespace ColdStartV13.WeightedGibbsEntropy

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def weightEntropy (μ : Measure E) (w : E → ℝ) : ℝ :=
  (∫ x, w x*Real.log (w x) ∂μ) - (∫ x, w x ∂μ)*Real.log (∫ x, w x ∂μ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded_weight_tilt_facts (μ : Measure E) [IsProbabilityMeasure μ] {w : E → ℝ}
    (hw : Measurable w) {a M : ℝ} (ha : 0 < a) (hb : ∀ x, w x ∈ Icc a M) :
    let p := μ.tilted (fun x => Real.log (w x))
    IsProbabilityMeasure p ∧ klDiv p μ ≠ ⊤ ∧
      (∫ x, w x ∂μ)*(klDiv p μ).toReal = weightEntropy μ w := by
  let ell := fun x => Real.log (w x)
  let Z := ∫ x, w x ∂μ
  let p := μ.tilted ell
  have hwpos (x : E) := ha.trans_le (hb x).1
  have hwI : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hwpos x).le]; exact (hb x).2)
  have haZ : a ≤ Z := by
    have h := integral_mono (integrable_const a) hwI fun x => (hb x).1
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hZ := ha.trans_le haZ
  have hex : (fun x => Real.exp (ell x)) = w := funext fun x => Real.exp_log (hwpos x)
  have hf : Integrable (fun x => Real.exp (ell x)) μ := by rwa [hex]
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hf
  have hpac : p ≪ μ := tilted_absolutelyContinuous _ _
  have hl : Measurable ell := Real.measurable_log.comp hw
  have hll := llr_tilted_left (μ:=μ) (ν:=μ) Measure.AbsolutelyContinuous.rfl hf hl.aemeasurable
  rw [hex] at hll
  have hll' : llr p μ =ᵐ[p] fun x => ell x-Real.log Z := by
    filter_upwards [hpac.ae_le hll, hpac.ae_le (llr_self μ)] with x hx hself
    change llr μ μ x = 0 at hself
    exact hx.trans (by rw [hself,add_zero])
  have hlogBound (x : E) : ‖ell x‖ ≤ |Real.log a|+|Real.log M| := by
    have h₁ := Real.log_le_log ha (hb x).1
    have h₂ := Real.log_le_log (hwpos x) (hb x).2
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith only [h₁, neg_abs_le (Real.log a), abs_nonneg (Real.log M)]
    · linarith only [h₂, le_abs_self (Real.log M), abs_nonneg (Real.log a)]
  have hellp : Integrable ell p := Integrable.of_bound hl.aestronglyMeasurable _
    (Eventually.of_forall hlogBound)
  have hllI : Integrable (llr p μ) p := (hellp.sub (integrable_const _)).congr hll'.symm
  have hK : klDiv p μ ≠ ⊤ := by rw [klDiv_of_ac_of_integrable hpac hllI]; exact ENNReal.ofReal_ne_top
  refine ⟨inferInstance,hK,?_⟩
  have hK_eq := toReal_klDiv_of_measure_eq hpac (by rw [measure_univ,measure_univ])
  rw [hK_eq,integral_congr_ae hll',integral_sub hellp (integrable_const _),
    integral_const,probReal_univ,one_smul]
  have hell : (∫ x, ell x ∂p) = (∫ x, w x*ell x ∂μ)/Z := by
    unfold p
    rw [integral_tilted,← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Real.exp (ell x)/(∫ y, Real.exp (ell y) ∂μ)) • ell x = _
    rw [congrFun hex x,hex,smul_eq_mul]
    change w x/Z*ell x = w x*ell x/Z
    ring
  rw [hell]
  change Z*((∫ x, w x*ell x ∂μ)/Z-Real.log Z) =
    (∫ x, w x*ell x ∂μ)-Z*Real.log Z
  field_simp [hZ.ne']

theorem bounded_weight_tilt_memLp_four (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp (id : E → E) 4 μ) {w : E → ℝ} (hw : Measurable w)
    {a M : ℝ} (ha : 0 < a) (hb : ∀ x, w x ∈ Icc a M) :
    MemLp (id : E → E) 4 (μ.tilted (fun x => Real.log (w x))) := by
  have hwp (x : E) := ha.trans_le (hb x).1
  have hI : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hwp x).le]; exact (hb x).2)
  have hex : (fun x => Real.exp (Real.log (w x))) = w := funext fun x => Real.exp_log (hwp x)
  have hIexp : Integrable (fun x => Real.exp (Real.log (w x))) μ := by rwa [hex]
  have hN : Integrable (fun x : E => ‖x‖^4) μ := hμ.integrable_norm_pow'
  have hNt : Integrable (fun x : E => ‖x‖^4) (μ.tilted (fun x => Real.log (w x))) := by
    apply (integrable_tilted_iff hIexp _).2
    simp only [smul_eq_mul,Real.exp_log (hwp _)]
    refine (hN.const_mul M).mono'
      (hw.mul ((continuous_norm.pow 4).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwp x).le (by positivity))]
    exact mul_le_mul_of_nonneg_right (hb x).2 (by positivity)
  apply (integrable_norm_rpow_iff continuous_id'.aestronglyMeasurable
    (show (4:ℝ≥0∞) ≠ 0 by norm_num) (by norm_num)).1
  simpa using hNt

theorem bounded_weight_gibbs_eq {V w : E → ℝ} (hV : Continuous V) (hw : Measurable w)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {a M : ℝ} (ha : 0 < a) (hb : ∀ x, w x ∈ Icc a M) :
    let U := fun x => V x-Real.log (w x)
    Integrable (fun x => Real.exp (-U x)) (volume : Measure E) ∧
      gibbs U = (gibbs V).tilted (fun x => Real.log (w x)) := by
  let U := fun x => V x-Real.log (w x)
  have hW (x : E) : Real.exp (-U x) = Real.exp (-V x)*w x := by
    unfold U
    rw [neg_sub,sub_eq_add_neg,add_comm,Real.exp_add,Real.exp_log (ha.trans_le (hb x).1)]
  constructor
  · change Integrable (fun x => Real.exp (-U x)) volume
    simp_rw [hW]
    have hMeas : Measurable (fun x => Real.exp (-V x)*w x) :=
      (Real.continuous_exp.comp hV.neg).measurable.mul hw
    refine (hIV.mul_const M).mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (ha.trans_le (hb x).1).le)]
    exact mul_le_mul_of_nonneg_left (hb x).2 (Real.exp_nonneg _)
  · unfold gibbs
    rw [tilted_tilted hIV]
    congr 1
    funext x
    change -(V x-Real.log (w x)) = -V x+Real.log (w x)
    ring

end
end ColdStartV13.WeightedGibbsEntropy
