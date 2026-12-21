import ColdStartV13.GibbsCurvature
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A normalizable continuous convex potential has a finite first
moment. A single tightness estimate bounds the sublevel set: any
arbitrarily distant sublevel point would translate an entire
fixed-volume ball into the tail. -/
namespace ColdStartV13.ConvexGibbsFirstMoment
open Set Filter Topology MeasureTheory
open ColdStartV13.GibbsCurvature
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem convex_integrable_sublevel_bounded {U : E → ℝ} (hU : Continuous U)
    (hconv : ConvexOn ℝ (univ : Set E) U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, U x ≤ U 0+1 → ‖x‖ < R := by
  have hO : ∀ᶠ x in 𝓝 (0:E), U x < U 0+1 :=
    hU.continuousAt.eventually_lt continuousAt_const (by linarith)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hO
  let p := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))
  have hp : IsFiniteMeasure p := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  let ε := ENNReal.ofReal (Real.exp (-(U 0+1))) * (volume : Measure E) (Metric.ball (0:E) (r/2))
  have hε : 0 < ε := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (Metric.measure_ball_pos (volume : Measure E) _ (half_pos hr)).ne'
  obtain ⟨K,hK,hKp⟩ := exists_isCompact_closure_measure_compl_lt p ε hε
  obtain ⟨A,hA⟩ := hK.isBounded.subset_closedBall (0:E)
  let a := max 1 A
  let R := 2*a+r+1
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,fun x hx => ?_⟩
  by_contra! hlarge
  let c := (1/2:ℝ) • x
  let S := Metric.ball c (r/2)
  have hS (y : E) (hy : y ∈ S) : U y ≤ U 0+1 := by
    let z := (2:ℝ) • (y-c)
    have hz : z ∈ Metric.ball (0:E) r := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul]
      have hh : ‖y-c‖ < r/2 := by simpa [S,Metric.mem_ball,dist_eq_norm] using hy
      norm_num
      linarith
    have ht : (1/2:ℝ) • x+(1/2:ℝ) • z = y := by
      dsimp [z,c]
      rw [smul_smul]
      norm_num
    have H := hconv.2 (Set.mem_univ x) (Set.mem_univ z)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    rw [ht] at H
    change U y ≤ (1/2:ℝ)*U x+(1/2:ℝ)*U z at H
    have hzU : U z < U 0+1 := hBall hz
    linarith only [H,hx,hzU]
  have hSZ : S ⊆ Kᶜ := by
    intro y hy hyK
    have hyA : ‖y‖ ≤ A := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA (subset_closure hyK)
    have hh : ‖y-c‖ < r/2 := by simpa only [S,Metric.mem_ball,dist_eq_norm] using hy
    have hhc : ‖c-y‖ ≤ r/2 := (norm_sub_rev c y).trans_le hh.le
    have hcb := (norm_le_norm_sub_add c y).trans (add_le_add hhc (hyA.trans (le_max_right (1:ℝ) A)))
    rw [show ‖c‖ = ‖x‖/2 by dsimp [c]; rw [norm_smul]; norm_num; ring] at hcb
    dsimp [R] at hlarge
    linarith
  have hvS : (volume : Measure E) S = volume (Metric.ball (0:E) (r/2)) := by
    rw [show S = (fun y : E => y+(-c)) ⁻¹' Metric.ball (0:E) (r/2) by
      ext y
      simp only [S,Metric.mem_ball,mem_preimage,dist_eq_norm,sub_eq_add_neg,neg_zero,add_zero]]
    rw [measure_preimage_add_right]
  have hpS : ε ≤ p S := by
    rw [show p S = ∫⁻ y in S, ENNReal.ofReal (Real.exp (-U y)) from
      withDensity_apply _ Metric.isOpen_ball.measurableSet]
    have hE : ∀ᵐ y ∂(volume : Measure E).restrict S, ENNReal.ofReal (Real.exp (-(U 0+1))) ≤
        ENNReal.ofReal (Real.exp (-U y)) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hS y hy)))
    have h := lintegral_mono_ae hE
    rw [lintegral_const,Measure.restrict_apply_univ,hvS] at h
    exact h
  exact (not_lt_of_ge (hpS.trans (measure_mono hSZ))) hKp

theorem convex_gibbs_first_moment {U : E → ℝ} (hU : Continuous U)
    (hconv : ConvexOn ℝ (univ : Set E) U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    Integrable (fun x : E => x) (gibbs U) := by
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
  let C := 2*R*Real.exp (-U 0/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ((hi.const_mul R).add (hhalf.const_mul C)).mono'
    ((Real.continuous_exp.comp hU.neg).smul continuous_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖Real.exp (-U x) • x‖ ≤ R*Real.exp (-U x)+C*Real.exp (-U x/2)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : R ≤ ‖x‖
  · have hE : ‖x‖/(2*R) ≤ Real.exp ((U x-U 0)/2) := by
      have hh := hlin x hx
      calc ‖x‖/(2*R) ≤ (U x-U 0)/2 := by rw [div_mul_eq_div_div_swap]; linarith only [hh]
           _ ≤ _ := by linarith [Real.add_one_le_exp ((U x-U 0)/2)]
    have hz : ‖x‖ ≤ (2*R)*Real.exp ((U x-U 0)/2) := by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hE
    calc
      _ ≤ Real.exp (-U x)*((2*R)*Real.exp ((U x-U 0)/2)) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = C*Real.exp (-U x/2) := by
        dsimp [C]
        rw [← mul_left_comm (2*R),← Real.exp_add,mul_assoc (2*R),← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hR.le (Real.exp_pos _).le)
  · exact ((mul_le_mul_of_nonneg_left (le_of_not_ge hx) (Real.exp_pos _).le).trans_eq (mul_comm ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hC (Real.exp_pos _).le))

end
end ColdStartV13.ConvexGibbsFirstMoment
