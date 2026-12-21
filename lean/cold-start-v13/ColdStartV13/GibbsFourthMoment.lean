import ColdStartV13.GibbsCurvature

/-!
# Gaussian domination yields the fourth moment of the genuine Gibbs law

The proof is independent of any smoothness of the potential or any
functional inequality. A specified minimizing point and positive strong
convexity suffice.
-/
namespace ColdStartV13.GibbsFourthMoment
open MeasureTheory Filter Set InnerProductSpace
open ColdStartV13.GibbsCurvature
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem gaussian_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖^2)) volume := by
  have hcx : Integrable
      (fun x : E => Complex.exp (-(a : ℂ) * (‖x‖ : ℂ)^2 + 0 * (⟪(0 : E), x⟫ : ℂ))) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := (a : ℂ)) (w := (0 : E)) (c := 0) (by simpa using ha)
  have hre := hcx.re
  rw [RCLike.re_eq_complex_re] at hre
  refine hre.congr ?_
  filter_upwards with x
  simp only [zero_mul, add_zero]
  rw [show -(a : ℂ) * (‖x‖ : ℂ)^2 = ((-a * ‖x‖^2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_ofReal_re]

private theorem fourth_le_exp {a r : ℝ} (ha : 0 < a) :
    r^4 ≤ (a⁻¹)^2*Real.exp (2*a*r^2) := by
  have hu : 0 ≤ a*r^2 := mul_nonneg ha.le (sq_nonneg _)
  have he : a*r^2 ≤ Real.exp (a*r^2) := by
    linarith only [Real.add_one_le_exp (a*r^2)]
  have he2 := pow_le_pow_left₀ hu he 2
  rw [← Real.exp_nat_mul] at he2
  have hscale := mul_le_mul_of_nonneg_left he2 (sq_nonneg (a⁻¹))
  convert hscale using 1
  · field_simp
  · congr 2
    push_cast
    ring

theorem gibbs_fourth_moment_of_quadratic_lower {V : E → ℝ} {k c : ℝ}
    (hk : 0 < k) (hV : Continuous V)
    (hi : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (x₀ : E) (hlower : ∀ x, c+k*‖x-x₀‖^2 ≤ V x) :
    MemLp (id : E → E) 4 (gibbs V) := by
  let a := k/4
  have ha : 0 < a := by dsimp [a]; positivity
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hi
  have hW : Integrable (fun x => Real.exp (-V x)*‖x-x₀‖^4) (volume : Measure E) := by
    let C := Real.exp (-c)*(a⁻¹)^2
    refine (((gaussian_integrable (E:=E) (a := k/2) (by positivity)).comp_sub_right x₀).const_mul C).mono'
      (hV.neg.rexp.mul ((continuous_id.sub continuous_const).norm.pow 4)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := fourth_le_exp ha (r := ‖x-x₀‖)
    have h2 : Real.exp (-V x) ≤ Real.exp (-c - k*‖x-x₀‖^2) :=
      Real.exp_le_exp.mpr (by linarith only [hlower x])
    refine (mul_le_mul h2 h1 (by positivity) (Real.exp_nonneg _)).trans_eq ?_
    dsimp [C,a]
    rw [mul_left_comm, ← Real.exp_add,
      show -c - k*‖x-x₀‖^2+2*(k/4)*‖x-x₀‖^2 = -c + (-(k/2))*‖x-x₀‖^2 by ring,
      Real.exp_add]
    ring
  have hI : Integrable (fun x => ‖x-x₀‖^4) (gibbs V) := by
    rw [gibbs,integrable_tilted_iff hi]
    simpa only [smul_eq_mul] using hW
  have hc : MemLp (fun x => x-x₀) 4 (gibbs V) := by
    apply (integrable_norm_rpow_iff (continuous_id.sub continuous_const).aestronglyMeasurable
      (show (4:ℝ≥0∞) ≠ 0 by norm_num) (by norm_num)).mp
    simpa using hI
  convert hc.add (memLp_const x₀) using 1
  ext x
  simp

theorem gibbs_fourth_moment_of_mode {V : E → ℝ} {m : ℝ}
    (hm : 0 < m) (hV : Continuous V) (hsc : StrongConvexOn Set.univ m V)
    (x₀ : E) (hmode : ∀ x, V x₀ ≤ V x) :
    MemLp (id : E → E) 4 (gibbs V) :=
  gibbs_fourth_moment_of_quadratic_lower (by positivity : 0 < m/4) hV
    (gibbs_integrable_of_mode hm hsc hV x₀ hmode) x₀ (mode_quadratic hsc x₀ hmode)

end
end ColdStartV13.GibbsFourthMoment
