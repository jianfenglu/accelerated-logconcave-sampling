import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace ColdStartV13.VisitTerminalBetaGaussianCoercive
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

/-- A single coercivity constant for the true Gaussian mixture on
a compact beta neighborhood; the input's second Gaussian factor
remains available to integrate out all old momentum directions. -/
def decay (c M V : ℝ) := min (c/(2+4*M^2)) (1/(8*V))

theorem decay_pos {c M V : ℝ} (hc : 0<c) (hV : 0<V) :
    0<decay c M V := lt_min (div_pos hc (by positivity)) (by positivity)

theorem upper_energy {c M v V r : ℝ} (hc : 0<c) (hM : 0≤M)
    (hv : 0<v) (hV : v≤V) (hr : 0≤r) (m o : E) (hm : ‖m‖≤M*r) :
    decay c M V*‖o‖^2+(c/2)*r^2 ≤ c*r^2+‖m-o‖^2/(4*v) := by
  let D := decay c M V
  have hVp : 0<V := hv.trans_le hV
  have hD : 0≤D := (decay_pos hc hVp).le
  have htri : ‖o‖≤‖m-o‖+M*r := by
    calc
      ‖o‖=‖m-(m-o)‖ := by rw [sub_sub_cancel]
      _≤‖m‖+‖m-o‖ := norm_sub_le _ _
      _≤‖m-o‖+M*r := by linarith
  have ho : ‖o‖^2≤2*(M*r)^2+2*‖m-o‖^2 := by
    have h₁ := sq_le_sq₀ (norm_nonneg o) (add_nonneg (norm_nonneg _) (mul_nonneg hM hr)) |>.mpr htri
    nlinarith only [h₁,sq_nonneg (‖m-o‖-M*r)]
  have hDm : D*(2*M^2)≤c/2 := by
    have h₁ : D≤c/(2+4*M^2) := min_le_left _ _
    have h₂ := (le_div_iff₀ (show 0<2+4*M^2 by positivity)).mp h₁
    linarith only [hD,h₂]
  have hDv : D*2≤1/(4*v) := by
    have h₁ : D≤1/(8*V) := min_le_right _ _
    have h₂ : D*2≤1/(4*V) := by
      calc
        D*2 ≤ (1/(8*V))*2 := mul_le_mul_of_nonneg_right h₁ (by norm_num)
        _ = 1/(4*V) := by field_simp [hVp.ne']; norm_num
    exact h₂.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hV (by norm_num)))
  change D*‖o‖^2+(c/2)*r^2≤_
  have h₁ := mul_le_mul_of_nonneg_left ho hD
  have h₂ := mul_le_mul_of_nonneg_right hDm (sq_nonneg r)
  have h₃ := mul_le_mul_of_nonneg_right hDv (sq_nonneg ‖m-o‖)
  simp only [div_eq_mul_inv] at h₃ ⊢
  nlinarith only [h₁,h₂,h₃]

/-- Matching lower density exponent on the same neighborhood, with
the observed square and old raw square kept separate. -/
theorem lower_energy {v v₀ M r : ℝ} (hM : 0≤M) (hv₀ : 0<v₀)
    (hv : v₀≤v) (hr : 0≤r) (m o : E) (hm : ‖m‖≤M*r) :
    ‖m-o‖^2/(2*v) ≤ (M^2/v₀)*r^2+‖o‖^2/v₀ := by
  have hVp : 0<v := hv₀.trans_le hv
  have htri : ‖m-o‖≤M*r+‖o‖ := (norm_sub_le _ _).trans (add_le_add hm (le_refl ‖o‖))
  have hs : ‖m-o‖^2≤2*(M*r)^2+2*‖o‖^2 := by
    have h₁ := sq_le_sq₀ (norm_nonneg (m-o)) (add_nonneg (mul_nonneg hM hr) (norm_nonneg _)) |>.mpr htri
    nlinarith only [h₁,sq_nonneg (M*r-‖o‖)]
  apply ((div_le_div_of_nonneg_left (sq_nonneg ‖m-o‖) (by positivity : 0<2*v₀))
    (mul_le_mul_of_nonneg_left hv (by norm_num))).trans
  apply (div_le_iff₀ (show 0 < 2*v₀ by positivity)).2
  convert hs using 1
  field_simp [hv₀.ne']

end
end ColdStartV13.VisitTerminalBetaGaussianCoercive
#print axioms ColdStartV13.VisitTerminalBetaGaussianCoercive.upper_energy
#print axioms ColdStartV13.VisitTerminalBetaGaussianCoercive.lower_energy
