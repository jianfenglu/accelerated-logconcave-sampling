import ColdStartV13.ComparisonMomentStep
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity

/-! Exponential-square moments from the manuscript's Gaussian upper
density bound, on the actual joint position-observation ambient space. -/
namespace ColdStartV13.VisitAdjointDensityMoment

open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.ExponentialSquareMoment (HasMoment map_of_linear_growth)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pair_density_exponential_moment {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (q : E × E → ℝ≥0∞)
    (hq : ∀ᵐ y ∂(volume : Measure E).prod volume,
      q y ≤ ENNReal.ofReal (C * Real.exp (-b * ‖y‖^2))) :
    HasMoment (((volume : Measure E).prod volume).withDensity q) := by
  let η := b⁻¹
  have hη : 0 < η := inv_pos.mpr hb
  let A := ((Real.sqrt (2*Real.pi*η))⁻¹) ^ Module.finrank ℝ E
  have hA : 0 < A := by dsimp only [A]; positivity
  let d := fun x : E => ENNReal.ofReal (A * Real.exp (-‖x‖^2/(2*η)))
  let G : Measure E := (stdGaussian E).map (fun x : E => Real.sqrt η • x)
  have hG : G = volume.withDensity d := map_sqrt_smul_stdGaussian_eq_withDensity η hη
  have hd : Measurable d := by unfold d; fun_prop
  have hP : G.prod G = ((volume : Measure E).prod volume).withDensity
      (fun x => d x.1 * d x.2) := by rw [hG]; exact prod_withDensity hd hd
  let K := ENNReal.ofReal (C / A^2)
  have hD : ((volume : Measure E).prod volume).withDensity q ≤ K • (G.prod G) := by
    have hK : Measurable (fun x : E × E => d x.1 * d x.2) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
    rw [hP, ←withDensity_smul K hK]
    apply withDensity_mono
    filter_upwards [hq] with y hy
    refine hy.trans ?_
    have hA' : 0 ≤ A := hA.le
    have hDen : (2*η)⁻¹ = b/2 := by
      unfold η
      field_simp
    have h1 : ‖y.1‖^2 ≤ ‖y‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖y.1‖ ‖y.2‖) 2
    have h2 : ‖y.2‖^2 ≤ ‖y‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖y.1‖ ‖y.2‖) 2
    have he : -b*‖y‖^2 ≤ -‖y.1‖^2 / (2*η) + -‖y.2‖^2 / (2*η) := by
      simp only [div_eq_mul_inv, hDen]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb.le]
    change ENNReal.ofReal (C * Real.exp (-b*‖y‖^2)) ≤
      ENNReal.ofReal (C/A^2) *
        (ENNReal.ofReal (A*Real.exp (-‖y.1‖^2/(2*η))) *
          ENNReal.ofReal (A*Real.exp (-‖y.2‖^2/(2*η))))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A*Real.exp (-‖y.1‖^2/(2*η))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ C/A^2)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC
    rw [Real.exp_add] at hh
    refine hh.trans_eq ?_
    field_simp
  have hGM : HasMoment G := by
    apply map_of_linear_growth (by fun_prop) std_hasMoment (C:=Real.sqrt η)
    intro x
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg η]
  obtain ⟨a, ha, hI⟩ := prod_hasMoment hGM hGM
  exact ⟨a, ha, (hI.smul_measure ENNReal.ofReal_ne_top).mono_measure hD⟩

end
end ColdStartV13.VisitAdjointDensityMoment


