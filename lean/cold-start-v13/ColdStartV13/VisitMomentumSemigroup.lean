import ColdStartV13.VisitMomentumRegression
import ColdStartV13.VisitPosteriorStep
import ColdStartV13.OUGradientBudget

/-! Physical upper-to-lower OU marginal agrees with the absolute
smoothed conditional momentum law. -/
namespace ColdStartV13.VisitMomentumSemigroup
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitPrecisionGap
open ColdStartV13.HeatMarkCoupling ColdStartV13.VisitPosteriorStep ColdStartV13.OUGradientBudget
noncomputable section

variable {I : Type*} [Fintype I]
local notation "Ω" => (V I×V I)×V I
local notation "Γ" => (stdGaussian (V I))

def gainHeatTime (c p : ℝ) : ℝ := physicalNoiseVariance c p/(absoluteGain c p)^2

theorem physical_gain_positive {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    0 < absoluteGain c p := by
  have h := (spare_observation_bounds hc₀ hc₁ hp).1.1
  change (1/2:ℝ) ≤ absoluteGain c p at h
  linarith

theorem actual_gain_ratio {c p v : ℝ} (hc₁ : c ≤ 1/128) (hc₀ : 0 ≤ c)
    (hp : 10 ≤ p) (hpv : p ≤ v) :
    absoluteGain c p/absoluteGain c v = relativeGain c p v := by
  have hD : 0 < 1-c := by linarith
  have hV : 0 < spareVariance c v := by linarith [(spare_variance_bounds hc₀ hc₁ (hp.trans hpv)).1]
  unfold absoluteGain relativeGain
  field_simp [sqrt_pos.mpr hD |>.ne',sqrt_pos.mpr hV |>.ne']

theorem gainHeatTime_pos {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    0 < gainHeatTime c p := by
  have hh := physical_noise_lower hc₀ hc₁ hp
  have hp' : 0 < p := by linarith
  exact div_pos ((by positivity : 0 < 1/(2*p)).trans_le hh) (sq_pos_of_pos (physical_gain_positive hc₀ hc₁ hp))

theorem gainHeatTime_write_coeff {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) :
    absoluteGain c p*√(gainHeatTime c p) = √(physicalNoiseVariance c p) := by
  have ha := physical_gain_positive hc₀ hc₁ hp
  have hu := gainHeatTime_pos hc₀ hc₁ hp
  have hP : 0 < p := by linarith
  have hn : 0 ≤ physicalNoiseVariance c p :=
    (by positivity : 0 ≤ 1/(2*p)).trans (physical_noise_lower hc₀ hc₁ hp)
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt hn,gainHeatTime]
  field_simp

theorem relative_coeff_eq {c p v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) (hpv : p ≤ v) :
    0 ≤ gainHeatTime c p-gainHeatTime c v ∧
      √(1-(relativeGain c p v)^2) =
        absoluteGain c p*√(gainHeatTime c p-gainHeatTime c v) := by
  let a := absoluteGain c p
  let b := absoluteGain c v
  have ha : 0 < a := physical_gain_positive hc₀ hc₁ hp
  have hb : 0 < b := physical_gain_positive hc₀ hc₁ (hp.trans hpv)
  have hm : 0 ≤ 1-(relativeGain c p v)^2 := by
    rw [relative_gain_gap hc₀ hc₁ hp hpv]
    have hV := spare_variance_bounds hc₀ hc₁ (hp.trans hpv)
    have hP : 0 < 1+p := by linarith
    have hV' : 0 < 1+v := by linarith
    have hVar : 0 < spareVariance c v := by linarith
    exact div_nonneg (sub_nonneg.mpr hpv) (by positivity)
  have hEq :
      1-(relativeGain c p v)^2 = a^2*(gainHeatTime c p-gainHeatTime c v) := by
    rw [←actual_gain_ratio hc₁ hc₀ hp hpv,gainHeatTime,gainHeatTime]
    change 1-(a/b)^2 = a^2*((1-a^2)/a^2-(1-b^2)/b^2)
    field_simp
    ring
  have hnon : 0 ≤ gainHeatTime c p-gainHeatTime c v := by
    rw [hEq] at hm
    exact nonneg_of_mul_nonneg_right hm (sq_pos_of_pos ha)
  refine ⟨hnon,?_⟩
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hm,mul_pow,Real.sq_sqrt hnon,hEq]

theorem physical_law_heat_representation (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    physicalMomentumLaw μ c p =
      (μ.prod Γ).map (fun z => absoluteGain c p • (z.1+√(gainHeatTime c p) • z.2)) := by
  rw [physical_law_is_absolute_observation]
  congr 1
  funext z
  rw [smul_add,smul_smul,gainHeatTime_write_coeff hc₀ hc₁ hp]

open private measurable_early measurable_late from ColdStartV13.HeatMarkCoupling

theorem physical_lower_law_from_upper (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (hpv : p ≤ v) :
    physicalMomentumLaw μ c p =
      ((physicalMomentumLaw μ c v).prod Γ).map
        (fun z => relativeGain c p v • z.1+√(1-(relativeGain c p v)^2) • z.2) := by
  let a := absoluteGain c p
  let b := absoluteGain c v
  let w := gainHeatTime c v
  let s := gainHeatTime c p-w
  let r := relativeGain c p v
  have hb : 0 < b := physical_gain_positive hc₀ hc₁ (hp.trans hpv)
  have hw : 0 ≤ w := (gainHeatTime_pos hc₀ hc₁ (hp.trans hpv)).le
  obtain ⟨hS,hCoeff⟩ := relative_coeff_eq hc₀ hc₁ hp hpv
  have hrb : r*b = a := by dsimp [r,a,b]; rw [←actual_gain_ratio hc₁ hc₀ hp hpv]; exact div_mul_cancel₀ _ hb.ne'
  let Y := fun z : V I×V I => b • (z.1+√w • z.2)
  have hY : Measurable Y := by unfold Y; fun_prop
  let L := fun z : V I×V I => r • z.1+√(1-r^2) • z.2
  have hL : Measurable L := by unfold L; fun_prop
  have hA : Measurable (fun y : V I => a • y) := by fun_prop
  have hStep : ((μ.prod Γ).map Y).prod Γ = (coupledLaw μ).map (Prod.map Y id) := by
    unfold coupledLaw
    simpa only [Measure.map_id] using (Measure.map_prod_map (μ.prod Γ) Γ hY measurable_id)
  have hMap : L ∘ Prod.map Y id = (fun y : V I => a • y) ∘ late w s := by
    funext z
    change r • (b • (z.1.1+√w • z.1.2)) + √(1-r^2) • z.2 =
      a • ((z.1.1+√w • z.1.2)+√s • z.2)
    rw [smul_smul,hrb,hCoeff]
    change a • (z.1.1+√w • z.1.2)+(a*√s) • z.2 = a • ((z.1.1+√w • z.1.2)+√s • z.2)
    simp only [smul_add,smul_smul]
  rw [physical_law_heat_representation μ hc₀ hc₁ (hp.trans hpv)]
  change _ = (((μ.prod Γ).map Y).prod Γ).map L
  rw [hStep,Measure.map_map hL (hY.prodMap measurable_id),hMap,
    ←Measure.map_map hA (measurable_late w s),heat_mark_late_marginal μ hw hS,
    Measure.map_map hA (measurable_early (w+s)),
    show w+s = gainHeatTime c p by dsimp [s]; ring]
  rw [physical_law_heat_representation μ hc₀ hc₁ hp]
  have hMap₁ : ((μ.prod Γ).prod Γ).map Prod.fst = μ.prod Γ := by
    simp [Measure.map_fst_prod]
  rw [← hMap₁,Measure.map_map (by fun_prop) measurable_fst,coupledLaw]
  rfl

theorem physical_lower_law_matches_observedPair (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (hpv : p ≤ v)
    (ht : 0 ≤ ouPrecisionClock c v p) :
    physicalMomentumLaw μ c p =
      ((physicalMomentumLaw μ c v).prod Γ).map (observedPair (ouPrecisionClock c v p)) := by
  rw [physical_lower_law_from_upper μ hc₀ hc₁ hp hpv]
  congr 1
  funext z
  have hExp := clock_gain_matches hc₀ hc₁ hp hpv
  have hExp2 : exp (-2*ouPrecisionClock c v p) = (relativeGain c p v)^2 := by
    rw [←hExp,←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [observedPair_eq_ou ht,hExp,hExp2]

end
end ColdStartV13.VisitMomentumSemigroup
