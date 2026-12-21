import ColdStartV13.HeatTail

/-! Actual retained Gaussian observation likelihood at β<1, together
with the sharp quadratic bound necessary on a subunit local G slice. -/
namespace ColdStartV13.RetainedWarmLikelihood
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal ContDiff

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def scaledPrior (μ : Measure E) (β : ℝ) : Measure E := μ.map (fun p => β • p)
def retainedLaw (μ : Measure E) (β : ℝ) : Measure E :=
  (μ.prod (stdGaussian E)).map (fun a => β • a.1+Real.sqrt (1-β^2) • a.2)

def ell (μ : Measure E) (β : ℝ) (y : E) : ℝ :=
  Real.log (density (scaledPrior μ β) (1-β^2) y) -
    Real.log (prefactor E 1) + ‖y‖^2/2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem scaledPrior_probability (μ : Measure E) [IsProbabilityMeasure μ] (β : ℝ) :
    IsProbabilityMeasure (scaledPrior μ β) :=
  (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (fun p : E => β • p) μ from by fun_prop)).2
    inferInstance

omit [CompleteSpace E] in
theorem ell_contDiff (μ : Measure E) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) :
    ContDiff ℝ 2 (ell μ β) := by
  let : IsProbabilityMeasure (scaledPrior μ β) := scaledPrior_probability μ β
  obtain ⟨hD,hP⟩ := gaussian_density_contDiff_pos (scaledPrior μ β) (sub_pos.mpr hβ)
  have hN : ContDiff ℝ 2 (fun y : E => ‖y‖^2/2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact ((ContDiff.inner ℝ contDiff_id contDiff_id).div_const _)
  exact ((hD.log (fun y => (hP y).ne')).sub contDiff_const).add hN

omit [CompleteSpace E] in
theorem ell_upper (μ : Measure E) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) (y : E) :
    ell μ β y ≤ Real.log (prefactor E (1-β^2))-Real.log (prefactor E 1)+‖y‖^2/2 := by
  let ν := scaledPrior μ β
  let v := 1-β^2
  let : IsProbabilityMeasure ν := scaledPrior_probability μ β
  have hv : 0<v := sub_pos.mpr hβ
  have hb (z : E) : weight v y z ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hI : Integrable (weight v y) ν :=
    Integrable.of_bound (by unfold weight; fun_prop) 1
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (show 0≤weight v y z from Real.exp_nonneg _)]; exact hb z)
  have hZ : normalizer ν v y≤1 := by
    simpa only [normalizer,integral_const,probReal_univ,one_smul] using
      (integral_mono hI (integrable_const (1:ℝ)) hb)
  have hU : density ν v y≤prefactor E v := by
    unfold density
    exact mul_le_of_le_one_right (by unfold prefactor; positivity) hZ
  have hP := (gaussian_density_contDiff_pos ν hv).2 y
  unfold ell
  exact add_le_add (sub_le_sub_right (Real.log_le_log hP hU) _) le_rfl

set_option maxHeartbeats 450000 in
omit [CompleteSpace E] in
theorem retainedLaw_eq_tilted_reference_density (μ : Measure E) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) :
    retainedLaw μ β = (stdGaussian E).withDensity (fun y => ENNReal.ofReal (Real.exp (ell μ β y))) := by
  let ν := scaledPrior μ β
  let v := 1-β^2
  have hv : 0<v := sub_pos.mpr hβ
  let : IsProbabilityMeasure ν := scaledPrior_probability μ β
  have hMap : retainedLaw μ β = heatLaw ν v := by
    unfold retainedLaw heatLaw ν scaledPrior
    rw [show ((μ.map (fun p : E => β • p)).prod (stdGaussian E)) =
        (μ.prod (stdGaussian E)).map (Prod.map (fun p : E => β • p) id) from
        by simpa only [Measure.map_id] using (Measure.map_prod_map μ (stdGaussian E)
          (show Measurable (fun p : E => β • p) by fun_prop) measurable_id)]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hMap,heatLaw_eq_densityLaw ν hv]
  have hΓ : stdGaussian E = (volume : Measure E).withDensity
      (fun y => ENNReal.ofReal (prefactor E 1 * Real.exp (-‖y‖^2/2))) := by
    have h := map_sqrt_smul_stdGaussian_eq_withDensity (E:=E) 1 zero_lt_one
    rw [Real.sqrt_one,show (fun p : E => (1:ℝ) • p)=id from funext (fun p => one_smul ℝ p),Measure.map_id] at h
    simpa only [prefactor,mul_one,one_mul,mul_comm] using h
  let f := fun y : E => ENNReal.ofReal (prefactor E 1 * Real.exp (-‖y‖^2/2))
  let w := fun y : E => ENNReal.ofReal (Real.exp (ell μ β y))
  have hm : Measurable f := by unfold f; fun_prop
  have hw : Measurable w := (ell_contDiff μ hβ).continuous.measurable.exp.ennreal_ofReal
  calc
    _ = (volume : Measure E).withDensity (f*w) := ?_
    _ = ((volume : Measure E).withDensity f).withDensity w := withDensity_mul _ hm hw
    _ = _ := congrArg (fun ν : Measure E => ν.withDensity w) hΓ.symm
  unfold densityLaw
  congr 1
  funext y
  have hp : 0 < prefactor E 1 := by unfold prefactor; positivity
  have hy : 0 < density ν v y := (gaussian_density_contDiff_pos ν hv).2 y
  change ENNReal.ofReal (density ν v y) =
    ENNReal.ofReal (prefactor E 1*Real.exp (-‖y‖^2/2))*ENNReal.ofReal (Real.exp (ell μ β y))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold ell
  rw [Real.exp_add,Real.exp_sub,Real.exp_log hy,Real.exp_log hp]
  rw [show prefactor E 1*Real.exp (-‖y‖^2/2)*(density ν v y/prefactor E 1*Real.exp (‖y‖^2/2)) =
    prefactor E 1*(density ν v y/prefactor E 1)*(Real.exp (-‖y‖^2/2)*Real.exp (‖y‖^2/2)) by ring,
    ← Real.exp_add]
  rw [show -‖y‖^2/2+‖y‖^2/2=0 by ring,Real.exp_zero,mul_one]
  field_simp [hp.ne']


end
end ColdStartV13.RetainedWarmLikelihood
