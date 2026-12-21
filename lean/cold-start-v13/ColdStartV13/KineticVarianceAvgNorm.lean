import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVariance

/-! The raw η-near-optimal clock bound survives variance averaging. -/
namespace ColdStartV13.KineticVarianceAvgNorm
open MeasureTheory Set
open ColdStartV13.KineticVariance
noncomputable section

/-- A uniform physical current norm bound yields the exact same
normalization for its variance average and a usable absolute
shift constant. The condition uses the honest transport slack d. -/
theorem avg_current_bound {q : ℝ→ℝ} {T ξ hx k d : ℝ}
    (hT : 0 < T) (hξ : 0 < ξ)
    (hQ : ∀ u ∈ Icc 0 T, ξ*|q u| ≤ 2*Real.sqrt ((hx+d)*k)) :
    let C := 2*Real.sqrt ((hx+d)*k)/ξ
    (∀ u ∈ Icc 0 T, |q u| ≤ C) ∧ ξ*C = 2*Real.sqrt ((hx+d)*k) ∧
      |ξ*avg T q| ≤ 2*Real.sqrt ((hx+d)*k) := by
  dsimp only
  let C := 2*Real.sqrt ((hx+d)*k)/ξ
  have hC (u : ℝ) (hu : u ∈ Icc 0 T) : |q u| ≤ C :=
    (le_div_iff₀ hξ).mpr (by simpa only [mul_comm] using hQ u hu)
  have hE : ξ*C = 2*Real.sqrt ((hx+d)*k) := by
    unfold C
    exact mul_div_cancel₀ _ hξ.ne'
  refine ⟨hC,hE,?_⟩
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=q) (a:=0) (b:=T) (C:=C) (fun x hx => by
      rw [uIoc_of_le hT.le] at hx
      rw [Real.norm_eq_abs]
      exact hC x ⟨hx.1.le,hx.2⟩)
  have hNorm' : |∫ u in 0..T, q u| ≤ C*T := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos hT] using hNorm
  have hAvg : |avg T q| ≤ C := by
    rw [avg,abs_div,abs_of_pos hT]
    exact (div_le_iff₀ hT).mpr hNorm'
  rw [abs_mul,abs_of_pos hξ,← hE]
  exact mul_le_mul_of_nonneg_left hAvg hξ.le

end
end ColdStartV13.KineticVarianceAvgNorm

#print axioms ColdStartV13.KineticVarianceAvgNorm.avg_current_bound

#assert_standard_axioms ColdStartV13.KineticVarianceAvgNorm.avg_current_bound
