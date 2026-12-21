import ColdStartV13.HeatConditionalDissipation
import ColdStartV13.TwoNoiseScoreLaws

/-! Exact normalization between coordinate Fisher and average conditional Fisher. -/
namespace ColdStartV13.RelativeScoreFisher
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.HeatEquation ColdStartV13.HeatEndpoint ColdStartV13.HeatTail
open ColdStartV13.HeatConditionalDissipation ColdStartV13.RelativeDeBruijn
open InnerProductSpace
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "Γ" => stdGaussian E

/-- The score-vector norm is exactly the norm of the spatial log-ratio
Fréchet derivative (via the isometric Riesz identification). -/
theorem relative_logScore_norm (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {v : ℝ} (hv : 0 < v) (y : E) :
    ‖logDensityScore p v y-logDensityScore q v y‖ =
      ‖fderiv ℝ (logRatio (density p v) (density q v)) y‖ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hp,hp'⟩ := gaussian_density_contDiff_pos p hv
  obtain ⟨hq,hq'⟩ := gaussian_density_contDiff_pos q hv
  have hLp := ((hp.differentiable (by norm_num) y).hasFDerivAt.log (hp' y).ne').differentiableAt
  have hLq := ((hq.differentiable (by norm_num) y).hasFDerivAt.log (hq' y).ne').differentiableAt
  unfold logRatio
  have hDiff : fderiv ℝ (fun x => Real.log (density p v x)-Real.log (density q v x)) y =
      fderiv ℝ (fun x => Real.log (density p v x)) y -
      fderiv ℝ (fun x => Real.log (density q v x)) y := fderiv_sub hLp hLq
  rw [hDiff,logDensityScore,logDensityScore,← map_sub,LinearIsometryEquiv.norm_map]

/-- The conditional-Fisher contribution (normalized by v/2) equals the
full physical relative position-score energy before the momentum update. -/
theorem conditionalHeatFisher_eq_jointEnergy (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A E) [IsMarkovKernel κ] (q : Measure E) [IsProbabilityMeasure q]
    {v : ℝ} (hv : 0 < v)
    (hI : Integrable (fun z : A×(E×E) => ‖logDensityScore (κ z.1) v (heatObservation v z.2) -
        logDensityScore q v (heatObservation v z.2)‖^2)
       (μ ⊗ₘ (κ ×ₖ Kernel.const A Γ))) :
    conditionalHeatFisher μ κ q v =
      ENNReal.ofReal ((v/2) * (∫ z : A×(E×E), ‖logDensityScore (κ z.1) v (heatObservation v z.2) -
        logDensityScore q v (heatObservation v z.2)‖^2 ∂(μ ⊗ₘ (κ ×ₖ Kernel.const A Γ)))) := by
  let η := κ ×ₖ Kernel.const A Γ
  let f := fun z : A×(E×E) => ‖logDensityScore (κ z.1) v (heatObservation v z.2) -
        logDensityScore q v (heatObservation v z.2)‖^2
  have hfEq (a : A) : (∫ z, f (a,z) ∂η a) = relativeFisher (κ a) q v := by
    dsimp only [η,f]
    rw [Kernel.prod_apply,Kernel.const_apply,relativeFisher,heatLaw]
    have h0 : Measurable (heatObservation (E:=E) v) :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    have hHm : StronglyMeasurable (fun y : E =>
        ‖logDensityScore (κ a) v y-logDensityScore q v y‖^2) :=
      (((measurable_conditional_logScore κ hv).comp_measurable
           (show Measurable (fun y : E => (a,y)) from measurable_const.prodMk measurable_id)).sub
        ((measurable_conditional_logScore (Kernel.const Unit q) hv).comp_measurable
           (show Measurable (fun y : E => ((),y)) from measurable_const.prodMk measurable_id))).norm.pow 2
    have hn : AEStronglyMeasurable (fun y =>
        ‖fderiv ℝ (logRatio (density (κ a) v) (density q v)) y‖^2)
        (((κ a).prod Γ).map (heatObservation v)) := by
      simp_rw [← relative_logScore_norm (κ a) q hv]
      exact hHm.aestronglyMeasurable
    change _ = ∫ _, _ ∂((κ a).prod Γ).map (heatObservation v)
    rw [integral_map h0.aemeasurable hn]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z =>
      congrArg (fun x : ℝ => x^2) (relative_logScore_norm (κ a) q hv (heatObservation v z))
  change (∫⁻ a, ENNReal.ofReal ((v/2)*relativeFisher (κ a) q v) ∂μ) =
    ENNReal.ofReal ((v/2) * (∫ z, f z ∂(μ ⊗ₘ η)))
  have hi : Integrable f (μ ⊗ₘ η) := hI
  rw [Measure.integral_compProd hi,← integral_const_mul]
  have hI' : Integrable (fun a => ∫ z, f (a,z) ∂η a) μ := by
    have h := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).1 hi
    have hEq : (fun a => ∫ z, f (a,z) ∂η a) = fun a => ∫ z, ‖f (a,z)‖ ∂η a := by
      funext a
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).symm
    exact hEq ▸ h.2
  rw [ofReal_integral_eq_lintegral_ofReal (hI'.const_mul (v/2))
    (Filter.Eventually.of_forall fun _ => mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _)))]
  exact lintegral_congr fun a => by rw [hfEq]

/-- v13's scalar normalization of the first inequality in (heat), using
the genuine post-refresh position-score contraction and genuine conditional
momentum contraction as separate checked inputs. -/
theorem refresh_regularizer_le {R Iplus Itilde ell b ξ : ℝ} {Kplus Ktilde : ℝ≥0∞}
    (hI : Iplus ≤ Itilde) (hn : 0 ≤ Itilde)
    (hell : 0 ≤ ell) (hb : ell/2 ≤ b) (hξ : 0 ≤ ξ)
    (hK : Kplus ≤ ENNReal.ofReal (1/(1+ξ))*Ktilde)
    (hR : R = ell^2/128*Iplus) :
    ENNReal.ofReal R + ENNReal.ofReal ξ*Kplus ≤
      ENNReal.ofReal (b^2/2*Itilde) + ENNReal.ofReal (ξ/(1+ξ))*Ktilde := by
  have hB := (sq_le_sq₀ (by positivity : 0 ≤ ell/2) ((by positivity : 0 ≤ ell/2).trans hb)).2 hb
  have hc : ell^2/128 ≤ b^2/2 := by nlinarith only [hB, sq_nonneg ell]
  have hPos : ENNReal.ofReal R ≤ ENNReal.ofReal (b^2/2*Itilde) := by
    rw [hR]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hI (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc hn))
  have hMom : ENNReal.ofReal ξ*Kplus ≤ ENNReal.ofReal ξ*(ENNReal.ofReal (1/(1+ξ))*Ktilde) := by
    gcongr
  rw [← mul_assoc,← ENNReal.ofReal_mul hξ,div_eq_mul_inv,one_mul,← div_eq_mul_inv] at hMom
  exact add_le_add hPos hMom

end
end ColdStartV13.RelativeScoreFisher
