import ColdStartV13.VisitPostChartTaggedFourth
import ColdStartV13.VisitRetainedScoreMoment
namespace ColdStartV13.VisitPostChartHeatFourth
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.VisitActualSourceScoreFourth ColdStartV13.HeatTail ColdStartV13.VisitRetainedScoreMoment
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
theorem heat_unit (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : Integrable (id : E→E) ρ) :
    (∫⁻y, ENNReal.ofReal (‖fderiv ℝ (Real.log ∘ density ρ 1) y‖^4) ∂heatLaw ρ 1) ≤
      ∫⁻y:E,ENNReal.ofReal (‖y‖^4) ∂stdGaussian E := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let S := logDensityScore ρ 1
  let μ := ρ.prod (stdGaussian E)
  let Y := heatObservation (E:=E) 1
  let F := fun z : E×E=> -(Real.sqrt 1)⁻¹ • z.2
  have hY : Measurable Y := (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hs : StronglyMeasurable S := by
    have hh := measurable_conditional_logScore (Kernel.const Unit ρ) (zero_lt_one:(0:ℝ)<1)
    simpa [S,Function.comp_def] using hh.comp_measurable (measurable_const.prodMk measurable_id : Measurable (fun y:E=>((),y)))
  have hN : MemLp (id:E→E) 4 (stdGaussian E) := IsGaussian.memLp_id _ _ (by norm_num)
  have hF : MemLp F 4 μ := (hN.comp_snd ρ).const_smul _
  have hC : μ[F|(inferInstance:MeasurableSpace E).comap Y]=ᵐ[μ] fun z=>S (Y z) := gaussian_heat_score_noise ρ hρ (zero_lt_one:(0:ℝ)<1)
  have hQ : MemLp S 4 (heatLaw ρ 1) := heat_absolute_score_memLp ρ hρ zero_lt_one (by norm_num) (by norm_num)
  have ha (y:E) : ‖fderiv ℝ (Real.log ∘ density ρ 1) y‖=‖S y‖ := ((toDual ℝ E).symm.norm_map _).symm
  simp_rw [ha]
  have hN4 : Integrable (fun y:E=>‖y‖^4) (stdGaussian E) := hN.integrable_norm_pow (p:=4) (by norm_num)
  rw [←ofReal_integral_eq_lintegral_ofReal (hQ.integrable_norm_pow (p:=4) (by norm_num)) (ae_of_all _ (fun _=>by positivity)),
      ←ofReal_integral_eq_lintegral_ofReal hN4 (ae_of_all _ (fun _=>by positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫y,‖S y‖^4 ∂μ.map Y)≤_
  rw [integral_map hY.aemeasurable (hs.measurable.norm.pow_const 4).aestronglyMeasurable]
  have hJ : (∫z,‖μ[F|(inferInstance:MeasurableSpace E).comap Y] z‖^4 ∂μ)≤∫z,‖F z‖^4 ∂μ := by
    have hI : Integrable (fun z=>‖F z‖^((4:ℕ):ℝ)) μ := by simpa using hF.integrable_norm_pow (p:=4) (by norm_num)
    simpa only [Real.rpow_natCast] using (integral_norm_condExp_rpow_le (m:=(inferInstance:MeasurableSpace E).comap Y) (p:=((4:ℕ):ℝ)) (by norm_num) hI)
  calc
    _ = ∫z,‖μ[F|(inferInstance:MeasurableSpace E).comap Y] z‖^4 ∂μ := integral_congr_ae (hC.symm.mono (fun z hz=>congrArg (fun y:E=>‖y‖^4) hz))
    _ ≤ _ := hJ
    _ = _ := by
      change (∫z:E×E,‖-(Real.sqrt 1)⁻¹ • z.2‖^4 ∂ρ.prod (stdGaussian E))=_
      simp only [Real.sqrt_one,inv_one,neg_one_smul,norm_neg]
      rw [integral_fun_snd (fun y:E=>‖y‖^4)];simp
end
end ColdStartV13.VisitPostChartHeatFourth
#print axioms ColdStartV13.VisitPostChartHeatFourth.heat_unit

