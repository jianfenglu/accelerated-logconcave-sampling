import ColdStartV13.HeatMarkCoupling
import ColdStartV13.HeatTail

/-! True Gaussian heat score as the conditional mean of the noise. -/
namespace ColdStartV13.HeatNoiseScore
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatMarkCoupling
open ColdStartV13.GaussianPosterior
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "score_heat_atom%" nm:ident : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

def heatObservation (v : ℝ) (z : E×E) : E := z.1+Real.sqrt v • z.2

def logDensityScore (p : Measure E) (v : ℝ) (y : E) : E :=
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  (toDual ℝ E).symm (fderiv ℝ (fun x => Real.log (density p v x)) y)

theorem logDensityScore_eq (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) :
    logDensityScore p v y = v⁻¹ • ((∫ x, x ∂(ColdStartV13.GaussianConvolution.posterior p (Real.sqrt v) y))-y) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hP : HeatEquation.posterior p v y =
      ColdStartV13.GaussianConvolution.posterior p (Real.sqrt v) y := by
    unfold HeatEquation.posterior ColdStartV13.GaussianConvolution.posterior
    rw [Real.sq_sqrt hv.le]
  have hM := ((score_heat_atom% posterior_moments) p hv y).2.2.1
  rw [hP] at hM
  apply (toDual ℝ E).injective
  ext e
  rw [logDensityScore,LinearIsometryEquiv.apply_symm_apply,toDual_apply_apply]
  rw [show (fun x => Real.log (density p v x)) = -HeatEquation.potential p v by
    funext x; simp [HeatEquation.potential]]
  rw [fderiv_neg,neg_apply,hM,inner_smul_left]
  rw [← neg_sub,inner_neg_left]
  simp only [RCLike.conj_to_real,div_eq_mul_inv,mul_comm]
  ring

/-- The exact absolute position score of X+√vG is the conditional mark
−G/√v. A first moment allows expressing the proof via latent regression. -/
theorem gaussian_heat_score_noise (p : Measure E) [IsProbabilityMeasure p]
    (hp : Integrable (id : E→E) p) {v : ℝ} (hv : 0 < v) :
    let μ := p.prod (stdGaussian E)
    let m := (inferInstance : MeasurableSpace E).comap (heatObservation v)
    μ[fun z : E×E => -(Real.sqrt v)⁻¹ • z.2 | m] =ᵐ[μ]
      fun z => logDensityScore p v (heatObservation v z) := by
  dsimp only
  let μ := p.prod (stdGaussian E)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let r := Real.sqrt v
  let Y := heatObservation (E:=E) v
  have hy : Measurable Y :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hXm : Integrable (fun z : E×E => z.1) μ := hp.comp_fst _
  have hG : Integrable (fun z : E×E => z.2) μ :=
    (show Integrable (id : E→E) (stdGaussian E) from IsGaussian.integrable_id).comp_snd p
  have hY : Integrable Y μ := hXm.add (hG.smul r)
  have hYm : StronglyMeasurable[(inferInstance : MeasurableSpace E).comap Y] Y :=
    ((measurable_iff_comap_le.mpr le_rfl :
      @Measurable _ _ ((inferInstance : MeasurableSpace E).comap Y) _ Y)).stronglyMeasurable
  have hm := condExp_eq_posterior_of_joint μ p measurable_fst hy (Real.sqrt_pos.mpr hv)
    (show μ.map (fun z => (Y z,z.1)) = observationJoint p r from rfl) stronglyMeasurable_id hp
  have hYce : μ[Y | (inferInstance : MeasurableSpace E).comap Y] = Y := condExp_of_stronglyMeasurable hy.comap_le hYm hY
  have hDiff : (fun z : E×E => -(Real.sqrt v)⁻¹ • z.2) =
      fun z => v⁻¹ • (z.1-Y z) := by
    funext z
    change -r⁻¹ • z.2 = v⁻¹ • (z.1-(z.1+r • z.2))
    rw [sub_add_cancel_left,smul_neg,smul_smul,neg_smul]
    have hr : r^2=v := Real.sq_sqrt hv.le
    congr 2
    rw [← hr,pow_two,mul_inv,mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne',mul_one]
  rw [hDiff]
  refine (condExp_smul (μ:=μ) (v⁻¹) (fun z : E×E => z.1-Y z) ((inferInstance : MeasurableSpace E).comap Y)).trans ?_
  have hc := condExp_sub hXm hY ((inferInstance : MeasurableSpace E).comap Y)
  refine (hc.const_smul _).trans ?_
  rw [hYce]
  filter_upwards [hm] with z hz
  rw [logDensityScore_eq p hv]
  change v⁻¹ • (μ[fun z => z.1 | (inferInstance : MeasurableSpace E).comap Y] z - Y z) =
    v⁻¹ • ((∫ x, id x ∂(ColdStartV13.GaussianConvolution.posterior p (Real.sqrt v) (Y z)))-Y z)
  exact congrArg (fun x : E => v⁻¹ • (x-Y z)) hz

end
end ColdStartV13.HeatNoiseScore
