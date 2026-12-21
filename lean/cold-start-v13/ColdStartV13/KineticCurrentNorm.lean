import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exact Cauchy–Schwarz/Young normalization for the v13 current. -/
namespace ColdStartV13.KineticCurrentNorm
open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace ENNReal
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem square_norm_L2 {μ : Measure Ω} (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ z, ‖f z‖^2 ∂μ := by
  calc
    ‖f‖^2 = inner ℝ f f := real_inner_self_eq_norm_sq f |>.symm
    _ = _ := by rw [L2.inner_def]; simp only [real_inner_self_eq_norm_sq]

/-- The actual L² pairing estimate, with exactly the Talagrand and Gaussian
conditional-mean costs used in v13. The two moment estimates are inputs;
this does not claim to identify the optimal displacement or posterior. -/
theorem current_pairing_bound (μ : Measure Ω) {d p : Ω→E}
    (hd : MemLp d 2 μ) (hp : MemLp p 2 μ) {hell m hx k : ℝ}
    (hℓ : 0 < hell) (hm : 0 < m) (hx₀ : 0 ≤ hx) (hk₀ : 0 ≤ k)
    (hD : (∫ z, ‖d z‖^2 ∂μ) ≤ 2*hx/m) (hP : (∫ z, ‖p z‖^2 ∂μ) ≤ 2*k) :
    (hell*Real.sqrt m) * |(∫ z, inner ℝ (d z) (p z) ∂μ)/hell| ≤
        2*Real.sqrt (hx*k) ∧ 2*Real.sqrt (hx*k) ≤ hx+k := by
  let D := hd.toLp d
  let P := hp.toLp p
  have hI : (∫ z, inner ℝ (d z) (p z) ∂μ) = inner ℝ D P := by
    rw [L2.inner_def]
    exact integral_congr_ae <| (hd.coeFn_toLp.and hp.coeFn_toLp).mono
      (fun z ⟨hd',hp'⟩ => by
        change inner ℝ (d z) (p z) = inner ℝ (hd.toLp d z) (hp.toLp p z)
        rw [hd',hp'])
  have hd2 : ‖D‖^2 ≤ 2*hx/m := by
    rw [square_norm_L2]
    exact (integral_congr_ae (hd.coeFn_toLp.mono fun _ h => congrArg (fun x : E => ‖x‖^2) h)).trans_le hD
  have hp2 : ‖P‖^2 ≤ 2*k := by
    rw [square_norm_L2]
    exact (integral_congr_ae (hp.coeFn_toLp.mono fun _ h => congrArg (fun x : E => ‖x‖^2) h)).trans_le hP
  have hdN := Real.sqrt_le_sqrt hd2
  have hpN := Real.sqrt_le_sqrt hp2
  rw [Real.sqrt_sq (norm_nonneg _)] at hdN hpN
  have hn : |inner ℝ D P| ≤ Real.sqrt (2*hx/m)*Real.sqrt (2*k) := by
    have h0 : |inner ℝ D P| ≤ ‖D‖*‖P‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) D P
    exact h0.trans (mul_le_mul hdN hpN (norm_nonneg _) (Real.sqrt_nonneg _))
  have hE : Real.sqrt m*(Real.sqrt (2*hx/m)*Real.sqrt (2*k)) = 2*Real.sqrt (hx*k) := by
    rw [← mul_assoc,← Real.sqrt_mul hm.le,show m*(2*hx/m)=2*hx by field_simp [hm.ne']]
    have h₂ : Real.sqrt (2*hx) = Real.sqrt 2*Real.sqrt hx := Real.sqrt_mul (by norm_num) _
    have h₃ : Real.sqrt (2*k) = Real.sqrt 2*Real.sqrt k := Real.sqrt_mul (by norm_num) _
    rw [h₂,h₃,Real.sqrt_mul hx₀]
    have hS : Real.sqrt 2*Real.sqrt 2 = 2 := by rw [← pow_two,Real.sq_sqrt (by norm_num)]
    linear_combination hS * (Real.sqrt hx*Real.sqrt k)
  constructor
  · rw [hI,abs_div,abs_of_pos hℓ]
    have heq : hell*Real.sqrt m*(|inner ℝ D P|/hell)=Real.sqrt m*|inner ℝ D P| := by
      field_simp [hℓ.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq hE
  · rw [Real.sqrt_mul hx₀]
    nlinarith only [sq_nonneg (Real.sqrt hx-Real.sqrt k),Real.sq_sqrt hx₀,Real.sq_sqrt hk₀]

end
end ColdStartV13.KineticCurrentNorm
