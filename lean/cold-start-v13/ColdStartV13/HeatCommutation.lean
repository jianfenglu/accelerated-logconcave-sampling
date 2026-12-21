import ColdStartV13.FisherHeatTime

/-!
# Mixed time/space commutation for genuine Gaussian log-density scores

The mixed derivative is obtained twice, from Gaussian differentiation
in heat time and a spatial derivative of the normalizer's second
moment. The equality does not postulate smoothness of the prior.
-/

namespace ColdStartV13.HeatCommutation

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatMixedJets ColdStartV13.FisherHeatTime
open ColdStartV13.RelativeDeBruijn
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "moment_even_bound%" : term => do
  let mod := `ColdStartV13.HeatMixedJets
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `monomial_damping))

open Lean Elab Term Meta in
local elab "moment_odd_bound%" : term => do
  let mod := `ColdStartV13.HeatMixedJets
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `odd_kernel_le))

open Lean Elab Term Meta in
local elab "signed_int%" : term => do
  let mod := `ColdStartV13.HeatMixedJets
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `signed_kernel_integrable))

def secondKernelDerivative (u : ℝ) (y x : E) : E →L[ℝ] ℝ :=
  (weight u y x*(‖x-y‖^2/u-2)) • innerSL ℝ (x-y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem secondKernel_hasFDerivAt (u : ℝ) (y x : E) :
    HasFDerivAt (fun z => weight u z x*‖x-z‖^2) (secondKernelDerivative u y x) y := by
  have hL : HasFDerivAt (fun z : E => x-z) (-ContinuousLinearMap.id ℝ E) y := by
    exact (hasFDerivAt_id y).const_sub x
  have hn := hL.norm_sq
  have hp := ((hn.neg.mul_const ((2*u)⁻¹)).exp).mul hn
  convert hp using 1
  · funext z; unfold weight; rw [div_eq_mul_inv]; rfl
  ext z
  simp only [secondKernelDerivative, weight, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    inner_neg_right, add_apply, Pi.neg_apply]
  by_cases hu : u = 0
  · simp [hu]
  · rw [div_eq_mul_inv (-‖x-y‖^2) (2*u)]
    field_simp
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem secondKernelDerivative_bound {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y x : E, ‖secondKernelDerivative u y x‖ ≤ C := by
  let B₀ := (2*u)^0*((Nat.factorial 0) : ℝ)+(2*u)^1*((Nat.factorial 1) : ℝ)
  let B₁ := (2*u)^1*((Nat.factorial 1) : ℝ)+(2*u)^2*((Nat.factorial 2) : ℝ)
  refine ⟨B₁/u+2*B₀,by positivity,fun y x => ?_⟩
  rw [secondKernelDerivative,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ weight u y x from (Real.exp_pos _).le),innerSL_apply_norm]
  have hW : 0 ≤ weight u y x := (Real.exp_pos _).le
  have h₁ := (moment_odd_bound%) hu (le_refl u) 1 x y
  have h₀ := (moment_odd_bound%) hu (le_refl u) 0 x y
  have he : |‖x-y‖^2/u-2| ≤ ‖x-y‖^2/u+2 := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (show 0 ≤ ‖x-y‖^2/u by positivity),abs_of_pos (by norm_num : 0 < (2:ℝ))]
  calc
    _ ≤ weight u y x*(‖x-y‖^2/u+2)*‖x-y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hW) (norm_nonneg _)
    _ = (weight u y x*‖x-y‖^(2*1+1))/u + 2*(weight u y x*‖x-y‖^(2*0+1)) := by
      norm_num
      ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h₁ hu.le)
      (mul_le_mul_of_nonneg_left h₀ (by norm_num))

omit [FiniteDimensional ℝ E] in
private theorem secondKernelDerivative_measurable (u : ℝ) (y : E) :
    Measurable (secondKernelDerivative u y) := by
  have hc : Continuous (fun x => innerSL ℝ (x-y)) := by fun_prop
  unfold secondKernelDerivative weight
  fun_prop

private theorem secondKernelDerivative_integrable (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y : E) : Integrable (secondKernelDerivative u y) p := by
  obtain ⟨C,_,hC⟩ := secondKernelDerivative_bound (E:=E) hu
  exact Integrable.of_bound (secondKernelDerivative_measurable u y).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC y x)

theorem secondIntegral_hasFDerivAt (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y : E) :
    HasFDerivAt (secondIntegral p u) (∫ x, secondKernelDerivative u y x ∂p) y := by
  obtain ⟨C,_,hC⟩ := secondKernelDerivative_bound (E:=E) hu
  have hi (z : E) : Integrable (fun x => weight u z x*‖x-z‖^2) p := by
    have hc : Continuous (fun x => weight u z x*‖x-z‖^2) := by unfold weight; fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable (2*u)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ weight u z x*‖x-z‖^2 by unfold weight; positivity)]
    simpa only [mul_one,pow_one,Nat.factorial_one,Nat.cast_one] using (moment_even_bound%) 1 hu z x
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (bound:=fun _ => C)
    (Filter.univ_mem : Set.univ ∈ 𝓝 y) (Eventually.of_forall fun z => (hi z).aestronglyMeasurable)
    (hi y) (secondKernelDerivative_measurable u y).aestronglyMeasurable
    (Eventually.of_forall fun x z _ => hC z x) (integrable_const C)
    (Eventually.of_forall fun x z _ => secondKernel_hasFDerivAt u z x)

theorem secondIntegral_directional (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) :
    directional (secondIntegral p u) e y =
      signedMoment p u y e 1/u-2*signedMoment p u y e 0 := by
  unfold directional
  rw [(secondIntegral_hasFDerivAt p hu y).fderiv,
    ContinuousLinearMap.integral_apply (secondKernelDerivative_integrable p hu y)]
  unfold signedMoment
  rw [← integral_div,← integral_const_mul,
    ← integral_sub ((signed_int%) p hu 1 y e |>.div_const u)
      ((signed_int%) p hu 0 y e |>.const_mul 2)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [secondKernelDerivative, smul_apply, smul_eq_mul, innerSL_apply_apply, mul_one,
    mul_zero,pow_zero]
  rw [real_inner_comm (x-y) e]
  ring

private theorem normalizer_contDiff (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) : ContDiff ℝ 2 (normalizer p u) := by
  have hp : 0 < prefactor E u := by unfold prefactor; positivity
  have hf : normalizer p u = fun y => density p u y/prefactor E u := by
    funext y
    unfold density
    exact Eq.symm (mul_div_cancel_left₀ _ hp.ne')
  rw [hf]
  exact (gaussian_density_contDiff_pos p hu).1.div_const _

theorem normalizer_directional (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) :
    directional (normalizer p u) e y = signedMoment p u y e 0/u := by
  have hp : 0 < prefactor E u := by unfold prefactor; positivity
  have hd := (gaussian_density_contDiff_pos p hu).2 y
  have hz : 0 < normalizer p u y := pos_of_mul_pos_right hd hp.le
  have h₀ := log_density_directional p hu y e
  have h := ((normalizer_contDiff p hu).differentiable (by norm_num) y).hasFDerivAt.const_mul
    (prefactor E u)
  have hh := h.log hd.ne'
  change HasFDerivAt (fun z => Real.log (density p u z)) _ y at hh
  unfold directional at h₀ ⊢
  rw [hh.fderiv,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at h₀
  change (density p u y)⁻¹ * (prefactor E u * (fderiv ℝ (normalizer p u) y) e) = _ at h₀
  rw [show density p u y = prefactor E u*normalizer p u y from rfl] at h₀
  field_simp [hu.ne',hz.ne',hp.ne'] at h₀ ⊢
  exact h₀

def logHeatRate (p : Measure E) (u : ℝ) (y : E) : ℝ := (Δ (density p u)) y/(2*density p u y)

theorem logHeatRate_eq_moment (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y : E) :
    logHeatRate p u y = (secondIntegral p u y/normalizer p u y)/(2*u^2) -
      (Module.finrank ℝ E : ℝ)/(2*u) := by
  have hp : 0 < prefactor E u := by unfold prefactor; positivity
  have hd := (gaussian_density_contDiff_pos p hu).2 y
  have hz : 0 < normalizer p u y := pos_of_mul_pos_right hd hp.le
  rw [logHeatRate,laplacian_density p hu,density]
  field_simp [hu.ne',hp.ne',hz.ne']

/-- Commutation of the actual heat-time and directional log-density
derivatives, for every positive heat variance and any probability prior. -/
theorem logHeatRate_directional (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) :
    directional (logHeatRate p u) e y = scoreTangent p u y e := by
  have hp : 0 < prefactor E u := by unfold prefactor; positivity
  have hd := (gaussian_density_contDiff_pos p hu).2 y
  have hz : 0 < normalizer p u y := pos_of_mul_pos_right hd hp.le
  rw [show logHeatRate p u = _ from funext (logHeatRate_eq_moment p hu)]
  have h₁ := secondIntegral_hasFDerivAt p hu y
  have h₂ := ((normalizer_contDiff p hu).differentiable (by norm_num) y).hasFDerivAt
  have hInv := (hasFDerivAt_inv hz.ne').comp y h₂
  have h := (((h₁.mul hInv).mul_const ((2*u^2)⁻¹)).sub_const
    ((Module.finrank ℝ E : ℝ)/(2*u))).fderiv
  have he : (fun x => secondIntegral p u x / normalizer p u x / (2*u^2) -
        (Module.finrank ℝ E : ℝ)/(2*u)) =
      (fun x => secondIntegral p u x * (normalizer p u x)⁻¹ * (2*u^2)⁻¹ -
        (Module.finrank ℝ E : ℝ)/(2*u)) := by funext x; simp only [div_eq_mul_inv]
  unfold directional
  simp only [Pi.mul_apply,Function.comp_apply] at h
  rw [he,h]
  simp only [smul_apply,smul_eq_mul,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  have hf₁ := (secondIntegral_hasFDerivAt p hu y).fderiv
  rw [← hf₁]
  change (2*u^2)⁻¹*(secondIntegral p u y * (directional (normalizer p u) e y * -((normalizer p u y)^2)⁻¹) +
    (normalizer p u y)⁻¹*directional (secondIntegral p u) e y) =
      scoreTangent p u y e
  rw [secondIntegral_directional p hu, normalizer_directional p hu]
  unfold scoreTangent
  field_simp [hu.ne',hz.ne']
  ring

end
end ColdStartV13.HeatCommutation
