import ColdStartV13.SourceShiftedPlane
import ColdStartV13.HeatEndpoint
import ColdStartV13.HeatFlowVelocity

/-! # Gaussian-smoothed laws satisfy the actual V13 numerator condition

An exponential second moment before observation suffices for a Gaussian
upper density envelope after observation; polynomial score growth uses the
already checked heat spatial derivative bounds without a lower-tail premise.
-/
namespace ColdStartV13.HeatDensitySourceTail

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.RelativeDeBruijn ColdStartV13.SourceShiftedPlane
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heat_density_integral_one (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) :
    ∫ x, density p v x ∂volume = 1 := by
  let : IsProbabilityMeasure (heatLaw p v) := isProbabilityMeasure_heatLaw p v
  have h := (isProbabilityMeasure_iff.mp
    (inferInstance : IsProbabilityMeasure (heatLaw p v)))
  rw [heatLaw_eq_densityLaw p hv,densityLaw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal (density_integrable_volume p hv)
      (Eventually.of_forall fun x => ((gaussian_density_contDiff_pos p hv).2 x).le)] at h
  have hP : 0 ≤ ∫ x, density p v x ∂volume :=
    integral_nonneg (fun x => ((gaussian_density_contDiff_pos p hv).2 x).le)
  simpa only [ENNReal.toReal_ofReal hP, ENNReal.toReal_one] using congrArg ENNReal.toReal h

theorem heat_potential_density (p : Measure E) [IsProbabilityMeasure p] {v : ℝ} (hv : 0 < v) :
    normalizedDensity (HeatEquation.potential p v) = density p v := by
  have hh : (fun x => Real.exp (-HeatEquation.potential p v x)) = density p v := by
    funext x
    unfold HeatEquation.potential
    rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos p hv).2 x)]
  have hZ : partition (HeatEquation.potential p v) = 1 := by
    unfold partition
    rw [hh,heat_density_integral_one p hv]
  funext x
  unfold normalizedDensity
  rw [hZ,div_one]
  exact congrFun hh x

theorem gaussian_upper_of_exponential_moment (p : Measure E) [IsProbabilityMeasure p]
    {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hExp : Integrable (fun x => Real.exp (a*‖x‖^2)) p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ y, density p v y ≤ C*Real.exp (-c*‖y‖^2) := by
  let c := min (a/2) (1/(4*v))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcA : 2*c ≤ a := by have h : c ≤ a/2 := min_le_left _ _; linarith
  have hcv : 2*c ≤ 1/(2*v) := by
    have h : c ≤ 1/(4*v) := min_le_right _ _
    have he : 2*(1/(4*v)) = 1/(2*v) := by ring
    linarith only [h,he]
  have hPref : 0 < prefactor E v := by unfold prefactor; positivity
  have hM : 0 < ∫ x, Real.exp (a*‖x‖^2) ∂p := integral_exp_pos hExp
  refine ⟨prefactor E v * (∫ x, Real.exp (a*‖x‖^2) ∂p), c,
    mul_pos hPref hM,hc,?_⟩
  intro y
  have hW (x : E) : weight v y x ≤ Real.exp (-c*‖y‖^2) * Real.exp (a*‖x‖^2) := by
    have hn : ‖y‖ ≤ ‖x-y‖+‖x‖ := by
      have H := norm_sub_le x (x-y)
      rwa [sub_sub_cancel,add_comm] at H
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hn' : ‖y‖^2 ≤ 2*‖x-y‖^2+2*‖x‖^2 := by
      nlinarith only [hs,sq_nonneg (‖x-y‖-‖x‖)]
    have hC := mul_le_mul_of_nonneg_left hn' hc.le
    have hA := mul_le_mul_of_nonneg_right hcA (sq_nonneg ‖x‖)
    have hV := mul_le_mul_of_nonneg_right hcv (sq_nonneg ‖x-y‖)
    unfold weight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hV' : (2*c)*‖x-y‖^2 ≤ ‖x-y‖^2/(2*v) := by
      simpa only [div_eq_mul_inv,one_mul,mul_comm ((2*v)⁻¹) _] using hV
    rw [neg_div]
    have hC' : c*‖y‖^2 ≤ (2*c)*‖x-y‖^2+(2*c)*‖x‖^2 := hC.trans_eq (by ring)
    linarith only [hC',hV',hA]
  have hWmeas : AEStronglyMeasurable (weight v y) p := by
    unfold weight
    fun_prop
  have hWi : Integrable (weight v y) p := by
    refine (hExp.const_mul (Real.exp (-c*‖y‖^2))).mono' hWmeas ?_
    filter_upwards with x
    change ‖weight v y x‖ ≤ _
    have hw0 : 0 ≤ weight v y x := by unfold weight; exact Real.exp_nonneg _
    rw [Real.norm_of_nonneg hw0]
    exact hW x
  have h := integral_mono_ae hWi (hExp.const_mul (Real.exp (-c*‖y‖^2)))
    (Eventually.of_forall hW)
  change normalizer p v y ≤ _ at h
  rw [integral_const_mul] at h
  unfold density
  have hh := mul_le_mul_of_nonneg_left h hPref.le
  linarith only [hh,show prefactor E v * (Real.exp (-c*‖y‖^2) *
      ∫ x, Real.exp (a*‖x‖^2) ∂p) =
    prefactor E v * (∫ x, Real.exp (a*‖x‖^2) ∂p) * Real.exp (-c*‖y‖^2) by ring]

theorem heat_density_source_tail (p : Measure E) [IsProbabilityMeasure p]
    {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hExp : Integrable (fun x => Real.exp (a*‖x‖^2)) p) :
    DensityTail (normalizedDensity (HeatEquation.potential p v)) := by
  rw [heat_potential_density p hv]
  obtain ⟨C,c,hC,hc,hUpper⟩ := gaussian_upper_of_exponential_moment p ha hv hExp
  obtain ⟨D,hD,hb⟩ := spatial_window_bounds p hv (le_refl v)
  refine ⟨C,c,D,1,hC,hc,hD.le,hUpper,?_⟩
  intro y
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hD.le (by positivity))
    ((gaussian_density_contDiff_pos p hv).2 y).le)
  intro e
  by_cases he : e = 0
  · simp [he]
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
  let u := ‖e‖⁻¹ • e
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hen.le),inv_mul_cancel₀ hen.ne']
  have h := (hb v ⟨le_refl _,le_refl _⟩ y u hu).2.2.2.1
  have heq : e = ‖e‖ • u := by
    rw [show ‖e‖ • u = ‖e‖ • (‖e‖⁻¹ • e) from rfl,smul_smul,mul_inv_cancel₀ hen.ne',one_smul]
  conv_lhs => rw [heq,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg e)]
  change ‖e‖ * ‖fderiv ℝ (density p v) y u‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg e)).trans_eq (by unfold growth1; rw [pow_one]; ring)

end
end ColdStartV13.HeatDensitySourceTail
