import ColdStartV13.KineticAverages
import ColdStartV13.KineticVarianceAvgNorm
import ColdStartV13.StandardAxiomAudit

/-! The genuine signed clock bound uses only the original per-variance
average, not the legacy relaxed outer recurrence. -/
namespace ColdStartV13.KineticRandomSlack
open MeasureTheory Filter
open ColdStartV13.Lyapunov ColdStartV13.KineticVariance ColdStartV13.KineticAverages
open scoped MeasureTheory
noncomputable section

/-- The variance normalization integrates the extra constant exactly. -/
theorem fixed_length_average_random {q qout D V : ℝ→ℝ} {ell ξ b C hx D₁ B e : ℝ}
    (hell : 0 < ell) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hM : Measurable q) (hC : ∀ u ∈ Set.Icc 0 (ell^2/ξ+b^2), |q u| ≤ C)
    (hqout : IntervalIntegrable qout volume 0 (ell^2/ξ))
    (hD : IntervalIntegrable D volume 0 (ell^2/ξ))
    (hV : IntervalIntegrable V volume 0 (ell^2/ξ))
    (hP : ∀ u ∈ Set.Icc 0 (ell^2/ξ),
      qout u-refresh ξ*q (u+b^2) ≤ -hx/8+D₁/2+3*D u/2+B+V u+e) :
    avg (ell^2/ξ) qout - avg (ell^2/ξ) q ≤
      -hx/8+D₁/2+3*avg (ell^2/ξ) D/2+B+avg (ell^2/ξ) V+3*ξ*C+e := by
  have h' : IntervalIntegrable (fun u => V u+e) volume 0 (ell^2/ξ) :=
    hV.add intervalIntegrable_const
  have h := fixed_length_average (hx:=hx) (D₁:=D₁) (B:=B) hell hξ hξ₁ hb hM hC hqout hD h'
    (fun u hu => by linarith only [hP u hu])
  have hT : ell^2/ξ ≠ 0 := by positivity
  have hC' : avg (ell^2/ξ) (fun u => V u+e) = avg (ell^2/ξ) V+e := by
    unfold avg
    rw [intervalIntegral.integral_add hV intervalIntegrable_const,add_div,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (ell^2/ξ),
      mul_div_cancel_right₀ _ hT]
  rw [hC'] at h
  linarith only [h]

end
end ColdStartV13.KineticRandomSlack
#assert_standard_axioms ColdStartV13.KineticRandomSlack.fixed_length_average_random


/-! Bounded genuine current and entropy observables automatically meet
all within-length variance integration requirements. -/
namespace ColdStartV13.KineticVarianceWindow
open Set MeasureTheory
open ColdStartV13.KineticVariance ColdStartV13.KineticRandomSlack
open ColdStartV13.KineticVarianceAvgNorm
open scoped MeasureTheory
noncomputable section

private theorem intervalIntegrable_bounded_real {q : ℝ→ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hM : Measurable q) (hC : ∀ u ∈ Icc 0 T, |q u| ≤ C) :
    IntervalIntegrable q volume 0 T := by
  have h1 : IntervalIntegrable (fun _ : ℝ => C) volume 0 T := intervalIntegrable_const
  refine h1.mono_fun' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hT] at hu
  exact hC u ⟨hu.1.le,hu.2⟩

/-- Pointwise kinetic estimates integrate with no extra moment
hypotheses within the compact variance window. -/
theorem fixed_length_average_of_bounds {q qout D V : ℝ→ℝ}
    {ell ξ b C Cout G R hx D₁ B e : ℝ}
    (hell : 0 < ell) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hM : Measurable q) (hMo : Measurable qout) (hMD : Measurable D) (hMV : Measurable V)
    (hC : ∀ u ∈ Icc 0 (ell^2/ξ+b^2), |q u| ≤ C)
    (hCo : ∀ u ∈ Icc 0 (ell^2/ξ), |qout u| ≤ Cout)
    (hD : ∀ u ∈ Icc 0 (ell^2/ξ), 0 ≤ D u ∧ ξ*D u ≤ 6*G)
    (hV : ∀ u ∈ Icc 0 (ell^2/ξ), 0 ≤ V u ∧ ξ*V u ≤ 256*R)
    (hP : ∀ u ∈ Icc 0 (ell^2/ξ),
      qout u-refresh ξ*q (u+b^2) ≤ -hx/8+D₁/2+3*D u/2+B+V u+e) :
    let T := ell^2/ξ
    avg T qout-avg T q ≤ -hx/8+D₁/2+3*avg T D/2+B+avg T V+3*ξ*C+e ∧
      0 ≤ avg T D ∧ ξ*avg T D ≤ 6*G ∧
      0 ≤ avg T V ∧ ξ*avg T V ≤ 256*R := by
  intro T
  have hT : 0 < T := div_pos (sq_pos_of_pos hell) hξ
  have hQ : IntervalIntegrable qout volume 0 T :=
    intervalIntegrable_bounded_real hT.le hMo hCo
  have hDI : IntervalIntegrable D volume 0 T := by
    apply intervalIntegrable_bounded_real hT.le hMD
    intro u hu
    rw [abs_of_nonneg (hD u hu).1]
    exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using (hD u hu).2)
  have hVI : IntervalIntegrable V volume 0 T := by
    apply intervalIntegrable_bounded_real hT.le hMV
    intro u hu
    rw [abs_of_nonneg (hV u hu).1]
    exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using (hV u hu).2)
  have hCond {f : ℝ→ℝ} {B : ℝ} (hf : IntervalIntegrable f volume 0 T)
      (hB : ∀ u ∈ Icc 0 T, 0 ≤ f u ∧ ξ*f u ≤ B) :
      0 ≤ avg T f ∧ ξ*avg T f ≤ B := by
    have hI : ∀ u ∈ Icc 0 T, f u ≤ B/ξ := by
      intro u hu
      exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using (hB u hu).2)
    have hP₀ : 0 ≤ ∫ u in 0..T, f u :=
      intervalIntegral.integral_nonneg hT.le (fun u hu => (hB u hu).1)
    have hP₁ : (∫ u in 0..T, f u) ≤ ∫ _ in 0..T, B/ξ :=
      intervalIntegral.integral_mono_on hT.le hf intervalIntegrable_const hI
    refine ⟨div_nonneg hP₀ hT.le,?_⟩
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm T] at hP₁
    have hh := (div_le_iff₀ hT).2 hP₁
    have h := mul_le_mul_of_nonneg_left hh hξ.le
    rwa [mul_div_cancel₀ _ hξ.ne'] at h
  obtain ⟨hD₀,hDB⟩ := hCond hDI hD
  obtain ⟨hV₀,hVB⟩ := hCond hVI hV
  exact ⟨fixed_length_average_random hell hξ hξ₁ hb hM hC hQ hDI hVI hP,hD₀,hDB,hV₀,hVB⟩

end
end ColdStartV13.KineticVarianceWindow

#print axioms ColdStartV13.KineticVarianceWindow.fixed_length_average_of_bounds

#assert_standard_axioms ColdStartV13.KineticVarianceWindow.fixed_length_average_of_bounds
