import ColdStartV13.VisitPosteriorStep
import ColdStartV13.OUGradientBudget
import ColdStartV13.GaussianSobolev

/-! Genuine absolute Gaussian observation of any retained-fibre prior.
The gain ratio identifies the actual OU Markov transition, not just its
covariance. This works also for the manuscript's scaled gain family. -/
namespace ColdStartV13.VisitGainFamilyObservation
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPosteriorStep ColdStartV13.OUGradientBudget
open ColdStartV13.HeatMarkCoupling
open private measurable_early measurable_late from ColdStartV13.HeatMarkCoupling
noncomputable section

variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))

def gainLaw (μ : Measure (V I)) (a : ℝ) : Measure (V I) :=
  (μ.prod Γ).map (fun z => a • z.1+√(1-a^2) • z.2)

def gainTime (a : ℝ) : ℝ := (1-a^2)/a^2

private theorem gain_time_nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    0 ≤ gainTime a := by
  have hq := pow_le_pow_left₀ ha ha₁ (2:ℕ)
  exact div_nonneg (by nlinarith) (sq_nonneg a)

private theorem gainLaw_heat_repr (μ : Measure (V I)) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    gainLaw μ a = (μ.prod Γ).map (fun z => a • (z.1+√(gainTime a) • z.2)) := by
  unfold gainLaw
  congr 1
  funext z
  have hA₂ := pow_le_pow_left₀ ha.le ha₁ (2:ℕ)
  have hC : a*√(gainTime a) = √(1-a^2) := by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt (gain_time_nonneg ha.le ha₁),sq_sqrt (by nlinarith),gainTime]
    field_simp
  rw [smul_add,smul_smul,hC]

theorem gain_lower_law_from_upper (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb₁ : b ≤ 1) :
    gainLaw μ a = ((gainLaw μ b).prod Γ).map
      (fun z => (a/b) • z.1+√(1-(a/b)^2) • z.2) := by
  let w := gainTime b
  let s := gainTime a-w
  let r := a/b
  have hb := ha.trans_le hab
  have ha₁ := hab.trans hb₁
  have hw : 0 ≤ w := gain_time_nonneg hb.le hb₁
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one₀ hb).mpr hab
  have hM : 0 ≤ 1-r^2 := by nlinarith [pow_le_pow_left₀ hr hr₁ (2:ℕ)]
  have hEq : 1-r^2 = a^2*s := by
    dsimp [r,s,w,gainTime]
    field_simp
    ring
  have hS : 0 ≤ s := by rw [hEq] at hM; exact nonneg_of_mul_nonneg_right hM (sq_pos_of_pos ha)
  have hCoeff : √(1-r^2) = a*√s := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt hM,mul_pow,sq_sqrt hS,hEq]
  have hrb : r*b = a := div_mul_cancel₀ _ hb.ne'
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
  rw [gainLaw_heat_repr μ hb hb₁]
  change _ = (((μ.prod Γ).map Y).prod Γ).map L
  rw [hStep,Measure.map_map hL (hY.prodMap measurable_id),hMap,
    ←Measure.map_map hA (measurable_late w s),heat_mark_late_marginal μ hw hS,
    Measure.map_map hA (measurable_early (w+s)),
    show w+s = gainTime a by dsimp [s]; ring]
  rw [gainLaw_heat_repr μ ha ha₁]
  have hMap₁ : ((μ.prod Γ).prod Γ).map Prod.fst = μ.prod Γ := by
    simp [Measure.map_fst_prod]
  rw [←hMap₁,Measure.map_map (by fun_prop) measurable_fst,coupledLaw]
  rfl

theorem gain_lower_law_observedPair (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb₁ : b ≤ 1) :
    let t := log b-log a
    gainLaw μ a = ((gainLaw μ b).prod Γ).map (observedPair t) := by
  let t := log b-log a
  have hb := ha.trans_le hab
  have ht : 0 ≤ t := sub_nonneg.mpr (log_le_log ha hab)
  have hExp : exp (-t) = a/b := by
    dsimp [t]
    rw [neg_sub,←log_div ha.ne' hb.ne',exp_log (div_pos ha hb)]
  have hExp2 : exp (-2*t) = (a/b)^2 := by
    rw [←hExp,←exp_nat_mul]
    congr 1
    push_cast
    ring
  dsimp only
  rw [gain_lower_law_from_upper μ ha hab hb₁]
  congr 1
  funext z
  change _ = observedPair t z
  rw [observedPair_eq_ou ht,hExp,hExp2]

end
end ColdStartV13.VisitGainFamilyObservation

open ColdStartV13.VisitGainFamilyObservation
#print axioms gain_lower_law_from_upper
#print axioms gain_lower_law_observedPair
