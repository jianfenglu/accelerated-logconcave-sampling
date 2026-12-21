import ColdStartV13.ConvexGibbsFirstMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! The normalizable continuous convex Gibbs reference has its genuine
second moment, not a separate tail hypothesis. -/
namespace ColdStartV13.ConvexGibbsSecondMoment
open Set Filter Topology MeasureTheory
open ColdStartV13.GibbsCurvature ColdStartV13.ConvexGibbsFirstMoment
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem convex_gibbs_second_moment {U : E → ℝ} (hU : Continuous U)
    (hconv : ConvexOn ℝ (univ : Set E) U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    MemLp (fun x : E => x) 2 (gibbs U) := by
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
  obtain ⟨R,hR,hRsub⟩ := convex_integrable_sublevel_bounded hU hconv hi
  have hlin (x : E) (hx : R ≤ ‖x‖) : U 0+‖x‖/R ≤ U x := by
    have hn := hR.trans_le hx
    let t := R/‖x‖
    have ht : 0 < t := div_pos hR hn
    have ht1 : t ≤ 1 := (div_le_one hn).mpr hx
    have hy : ‖t • x‖ = R := by rw [norm_smul,Real.norm_of_nonneg ht.le]; dsimp [t]; field_simp
    have hyU : U 0+1 < U (t • x) := by
      by_contra! H
      exact (lt_irrefl R) (hy ▸ hRsub _ H)
    have H := hconv.2 (Set.mem_univ x) (Set.mem_univ (0:E)) ht.le (sub_nonneg.mpr ht1)
      (show t+(1-t)=1 by ring)
    rw [smul_zero,add_zero] at H
    change U (t • x) ≤ t*U x+(1-t)*U 0 at H
    have hh : 1 ≤ t*(U x-U 0) := by nlinarith only [H,hyU]
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ ‖x‖/R by positivity)
    have ht' : ‖x‖/R*t = 1 := by dsimp [t]; field_simp
    rw [mul_one,← mul_assoc,ht',one_mul] at hmul
    linarith
  have hhalf : Integrable (fun x => Real.exp (-U x/2)) (volume : Measure E) := by
    have h := hi.comp_smul (R:=(1/2:ℝ)) (by norm_num)
    refine (h.const_mul (Real.exp (U 0/2))).mono'
      ((Real.continuous_exp.comp ((hU.neg).div_const 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ (0:E))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    rw [smul_zero,add_zero] at hc
    rw [smul_eq_mul,smul_eq_mul] at hc
    change ‖Real.exp (-U x/2)‖ ≤ Real.exp (U 0/2)*Real.exp (-U ((1/2:ℝ) • x))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hc])
  rw [gibbs,integrable_tilted_iff hi]
  let C := (4*R)^2*Real.exp (-U 0/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ((hi.const_mul (R^2)).add (hhalf.const_mul C)).mono'
    ((Real.continuous_exp.comp hU.neg).smul (continuous_norm.pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖Real.exp (-U x) • ‖x‖^2‖ ≤ R^2*Real.exp (-U x)+C*Real.exp (-U x/2)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : R ≤ ‖x‖
  · have hE : ‖x‖/(4*R) ≤ Real.exp ((U x-U 0)/4) := by
      have hh := hlin x hx
      calc ‖x‖/(4*R) ≤ (U x-U 0)/4 := by rw [div_mul_eq_div_div_swap]; linarith only [hh]
           _ ≤ _ := by linarith [Real.add_one_le_exp ((U x-U 0)/4)]
    have hz : ‖x‖ ≤ (4*R)*Real.exp ((U x-U 0)/4) := by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hE
    have hzz := pow_le_pow_left₀ (norm_nonneg x) hz 2
    rw [mul_pow,← Real.exp_nat_mul] at hzz
    have hz' : ‖x‖^2 ≤ (4*R)^2*Real.exp ((U x-U 0)/2) := by
      have he : (2:ℕ)*((U x-U 0)/4) = (U x-U 0)/2 := by push_cast; ring
      rwa [he] at hzz
    calc
      _ ≤ Real.exp (-U x)*((4*R)^2*Real.exp ((U x-U 0)/2)) :=
        mul_le_mul_of_nonneg_left hz' (Real.exp_pos _).le
      _ = C*Real.exp (-U x/2) := by
        dsimp [C]
        rw [← mul_left_comm ((4*R)^2),← Real.exp_add,mul_assoc ((4*R)^2),← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  · exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (le_of_not_ge hx) 2)
      (Real.exp_pos _).le).trans_eq (mul_comm ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hC (Real.exp_pos _).le))

end
end ColdStartV13.ConvexGibbsSecondMoment
