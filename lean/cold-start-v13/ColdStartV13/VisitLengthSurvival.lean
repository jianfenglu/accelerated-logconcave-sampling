import ColdStartV13.VisitGaussianFreshness
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Survival law of the actual sampled step length

The energy of two independent unit normals is exponential after the
factor one half. Polar change of variables and a one-dimensional
primitive establish the CDF directly from the indexed source law.
-/

namespace ColdStartV13.VisitLengthSurvival

open MeasureTheory ProbabilityTheory VisitGaussianSupply VisitOuterArithmetic
open VisitGaussianFreshness VisitScheduledDriver
open scoped Real ENNReal NNReal
open Set Real

noncomputable section

def pairEnergy (r : ℝ × ℝ) : ℝ := (r.1^2+r.2^2)/2

def normPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

theorem lengthPair_hasLaw {d : ℕ} (t : ℕ) :
    HasLaw (fun ω : Realization d => (readScalar ω t 0,readScalar ω t 1)) normPair (baseMeasure d) := by
  have h₀ : Measurable (fun ω : Realization d => ω (.inl (t,(0:Fin 2)))) := measurable_pi_apply _
  have h₁ : Measurable (fun ω : Realization d => ω (.inl (t,(1:Fin 2)))) := measurable_pi_apply _
  have hf := h₀.prodMk h₁
  refine ⟨hf.aemeasurable,?_⟩
  change (baseMeasure d).map (fun ω : Realization d => (ω _,ω _)) = _
  unfold baseMeasure normPair
  apply Measure.infinitePi_map_eval_prod
  intro he
  have hc : (0:Fin 2) = 1 := congrArg (fun x : ℕ × Fin 2 => x.2) (Sum.inl.inj he)
  exact (by decide : (0:Fin 2) ≠ 1) hc

private theorem densityPair (f : ℝ × ℝ → ℝ) :
    ∫ z, f z ∂normPair =
      ∫ z, ((2*π)⁻¹*exp (-pairEnergy z))*f z := by
  unfold normPair
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0) ≠ 0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF,smul_eq_mul,gaussianPDFReal,
    NNReal.coe_one,sub_zero,mul_one,pairEnergy]
  have hr : √(2*π)*√(2*π) = 2*π := Real.mul_self_sqrt (by positivity)
  have hc : (√(2*π))⁻¹*(√(2*π))⁻¹ = (2*π)⁻¹ := by
    rw [← mul_inv,hr]
  have hh : exp (-(z.1^2)/(2:ℝ))*exp (-(z.2^2)/(2:ℝ)) = exp (-((z.1^2+z.2^2)/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination f z * (√(2*π))⁻¹*(√(2*π))⁻¹*hh + f z * exp (-((z.1^2+z.2^2)/2))*hc

private theorem radialPrimitive (r : ℝ) :
    HasDerivAt (fun x : ℝ => -exp (-x^2/2)) (r*exp (-r^2/2)) r := by
  have h : HasDerivAt (fun x : ℝ => -(x^2)/2) (-r) r := by
    convert (((hasDerivAt_id r).pow 2).neg.div_const 2) using 1
    · ext x
      rfl
    · simp; ring
  convert h.exp.neg using 1; try rfl
  ring

private theorem radialCDF {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in Ioi (0:ℝ), r*(exp (-r^2/2)*(if r^2/2 ≤ x then 1 else 0))) = 1-exp (-x) := by
  let R := √(2*x)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = 2*x := Real.sq_sqrt (by positivity)
  have he (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : r^2/2 ≤ x ↔ r ≤ R := by
    constructor
    · intro h
      by_contra! hn
      have hlt : R^2 < r^2 := pow_lt_pow_left₀ hn hR (by decide)
      linarith
    · intro h
      have hle : r^2 ≤ R^2 := pow_le_pow_left₀ hr.le h 2
      linarith
  have ha :
      (∫ r in Ioi (0:ℝ), r*(exp (-r^2/2)*(if r^2/2 ≤ x then 1 else 0))) =
      ∫ r in Ioi (0:ℝ), (Iic R).indicator (fun r => r*exp (-r^2/2)) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r*(exp (-r^2/2)*(if r^2/2 ≤ x then 1 else 0)) = _
    by_cases hh : r ≤ R
    · simp [hh, (he r hr).mpr hh]
    · simp [hh, mt (he r hr).mp hh]
  rw [ha,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,← intervalIntegral.integral_of_le hR]
  have hI : IntervalIntegrable (fun r : ℝ => r*exp (-r^2/2)) volume 0 R :=
    (by fun_prop : Continuous (fun r : ℝ => r*exp (-r^2/2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radialPrimitive r) hI]
  simp [hR2, show -(2*x)/2 = -x by ring, sub_eq_add_neg,add_comm]

theorem pairEnergy_CDF {x : ℝ} (hx : 0 ≤ x) :
    normPair.real {z | pairEnergy z ≤ x} = 1-exp (-x) := by
  let S := {z | pairEnergy z ≤ x}
  have hS : MeasurableSet S := measurableSet_le (by unfold pairEnergy; fun_prop) measurable_const
  rw [← integral_indicator_one hS,densityPair]
  have hp (z : ℂ) : pairEnergy (Complex.measurableEquivRealProd z) = ‖z‖^2/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [pairEnergy, Complex.measurableEquivRealProd_apply,pow_two]
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ z : ℂ, (2*π)⁻¹ * exp (-pairEnergy (Complex.measurableEquivRealProd z)) *
    S.indicator 1 (Complex.measurableEquivRealProd z)) = _
  simp only [Set.indicator, S, Set.mem_ofPred_eq, hp, Pi.one_apply]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, ← neg_div]
  have he : (fun z : ℝ × ℝ => z.1*(exp (-z.1^2/2)*
      (if z.1^2/2 ≤ x then 1 else 0))) =
    (fun z : ℝ × ℝ => (z.1*(exp (-z.1^2/2)*(if z.1^2/2 ≤ x then 1 else 0)))*(1:ℝ)) := by simp
  rw [he, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun r : ℝ => r*(exp (-r^2/2)*(if r^2/2 ≤ x then 1 else 0)))
    (fun _ : ℝ => (1:ℝ)), radialCDF hx]
  have hA : (∫ _ in Ioo (-π) π, (1:ℝ)) = 2*π := by
    simp only [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal
      (by linarith [Real.pi_nonneg] : 0 ≤ π - -π), smul_eq_mul, mul_one]
    ring
  rw [hA]
  field_simp [Real.pi_ne_zero]

private theorem normPair_prob : IsProbabilityMeasure normPair := by
  unfold normPair
  infer_instance

theorem pairEnergy_survival {x : ℝ} (hx : 0 ≤ x) :
    normPair.real {z | x < pairEnergy z} = exp (-x) := by
  have := normPair_prob
  have hS : MeasurableSet {z | pairEnergy z ≤ x} :=
    measurableSet_le (by unfold pairEnergy; fun_prop) measurable_const
  have he : {z | x < pairEnergy z} = {z | pairEnergy z ≤ x}ᶜ := by
    ext z
    simp
  rw [he,measureReal_compl hS,pairEnergy_CDF hx]
  simp

private theorem length_equiv_energy {S u : ℝ} (hS : 0 < S) (hu : 0 ≤ u) (hu' : u < 1)
    (r : ℝ × ℝ) :
    (S/2)*(1+u) < sampleLength S r.1 r.2 ↔ u^2/(1-u^2) < pairEnergy r := by
  let E := pairEnergy r
  have hE : 0 ≤ E := by unfold E pairEnergy; positivity
  have hp : 0 < S/2 := by positivity
  have hD : 0 < 1-u^2 := sub_pos.mpr (by
    simpa using pow_lt_pow_left₀ hu' hu (by decide : 2 ≠ 0))
  change (S/2)*(1+u) < (S/2)*(1+√(E/(1+E))) ↔ u^2/(1-u^2) < E
  rw [mul_lt_mul_iff_right₀ hp, add_lt_add_iff_left, Real.lt_sqrt hu,
    lt_div_iff₀ (by linarith),div_lt_iff₀ hD]
  constructor <;> intro h <;> nlinarith

/-- The stated §6.1 survival evaluated at any x=2s/S−1 in the
interior of the actual sampled range. -/
theorem sampledLength_survival {d : ℕ} (t : ℕ) {S u : ℝ} (hS : 0 < S) (hu : 0 ≤ u) (hu' : u < 1) :
    (baseMeasure d).real {ω | (S/2)*(1+u) < sampleLength S (readScalar ω t 0) (readScalar ω t 1)} =
      exp (-(u^2/(1-u^2))) := by
  let A := {r : ℝ × ℝ | (S/2)*(1+u) < sampleLength S r.1 r.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by unfold sampleLength; fun_prop)
  have hLaw := lengthPair_hasLaw (d:=d) t
  change (baseMeasure d).real ((fun ω => (readScalar ω t 0,readScalar ω t 1)) ⁻¹' A) = _
  rw [← map_measureReal_apply_of_aemeasurable hLaw.aemeasurable hA, hLaw.map_eq]
  have he : A = {z | u^2/(1-u^2) < pairEnergy z} := by
    ext z
    exact length_equiv_energy hS hu hu' z
  rw [he,pairEnergy_survival]
  have hD : 0 ≤ 1-u^2 := sub_nonneg.mpr
    (by simpa using (pow_le_pow_left₀ hu hu'.le 2))
  positivity


end
end ColdStartV13.VisitLengthSurvival
