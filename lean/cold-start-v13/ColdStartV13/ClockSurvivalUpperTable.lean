import ColdStartV13.ClockSurvivalTablePrice

/-! The aggregate with the only length measurability that is needed: all
curvature-derivative prices are controlled by measurable upper bounds and need
not be assumed jointly measurable. The sum of individual survival prices
works even without any joint-in-length hypothesis. -/

namespace ColdStartV13.ClockSurvivalUpperTable
open MeasureTheory Set
open ColdStartV13.ClockSurvivalTablePrice
open scoped ENNReal
noncomputable section

theorem upper_table {B : Type*} [Fintype B] (d k : ℕ)
    (Z Q : Option B → ℝ → ℝ≥0∞) (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1)
    (tj : B→ℝ) {c : ℝ} (hc : 0<c) (hj : ∀ j,c≤tj j)
    {C R : ℝ≥0∞} (hC : C≠⊤)
    (hZ : ∀ j,AEMeasurable (Z j) (survivalMeasure d k))
    (hOU : ∀ j,∀ s,Q j s ≤ C*(Z j s+R)) :
    let μ := survivalMeasure d k
    let θ : Option B→ℝ≥0∞ := fun j => ENNReal.ofReal ((j.elim t tj)^2)
    let M := ⨆ j, θ j*(∫⁻ s, Z j s ∂μ)
    let D := ENNReal.ofReal (max 1 (c^2)⁻¹)
    (∫⁻ s, (∑ j : B, (Z (some j) s+Q (some j) s))+
      ENNReal.ofReal (t^2)*(Z none s+Q none s) ∂μ) ≤
      (Fintype.card (Option B) : ℝ≥0∞)*(D*M+C*(D*M+R)) := by
  classical
  intro μ θ M D
  let W := fun (j : Option B) (s : ℝ) => C*(Z j s+R)
  have hW (j : Option B) : AEMeasurable (W j) μ := aemeasurable_const.mul ((hZ j).add aemeasurable_const)
  apply le_trans _ (discrete_and_continuous_price d k Z W t ht₀ ht₁ tj hc hj hC hZ hW
    (fun _ => ae_of_all _ (fun _ => le_rfl)))
  apply lintegral_mono
  intro s
  exact add_le_add (Finset.sum_le_sum (fun j _ => add_le_add_right (hOU (some j) s) _))
    (mul_le_mul_right (add_le_add_right (hOU none s) _) _)

/-- Even length measurability of Z is unnecessary when the sum is taken
after the survival brackets. No pointwise or uniform bound on Z is assumed. -/
theorem sum_of_row_prices {B : Type*} [Fintype B] (d k : ℕ)
    (Z Q : Option B → ℝ → ℝ≥0∞) (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1)
    (tj : B→ℝ) {c : ℝ} (hc : 0<c) (hj : ∀ j,c≤tj j)
    {C R : ℝ≥0∞} (hC : C≠⊤)
    (hOU : ∀ j,∀ s,Q j s ≤ C*(Z j s+R)) :
    let μ := survivalMeasure d k
    let θ : Option B→ℝ≥0∞ := fun j => ENNReal.ofReal ((j.elim t tj)^2)
    let w : Option B→ℝ≥0∞ := fun j => j.elim (ENNReal.ofReal (t^2)) (fun _ => 1)
    let M := ⨆ j, θ j*(∫⁻ s, Z j s ∂μ)
    let D := ENNReal.ofReal (max 1 (c^2)⁻¹)
    (∑ j, w j*((∫⁻ s,Z j s ∂μ)+(∫⁻ s,Q j s ∂μ))) ≤
      (Fintype.card (Option B) : ℝ≥0∞)*(D*M+C*(D*M+R)) := by
  classical
  intro μ θ w M D
  have hD : 1≤D := ENNReal.one_le_ofReal.mpr (le_max_left _ _)
  have hw (j : Option B) : w j ≤ 1 := by
    cases j with
    | none => exact ENNReal.ofReal_le_one.mpr (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)])
    | some j => exact le_rfl
  have hθ (j : Option B) : w j ≤ D*θ j := by
    cases j with
    | none => exact (one_mul _).symm.le.trans (mul_le_mul_left hD _)
    | some j =>
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (c^2)⁻¹)*ENNReal.ofReal ((tj j)^2)
      rw [←ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
      have hs : c^2 ≤ (tj j)^2 := pow_le_pow_left₀ hc.le (hj j) 2
      calc
        (1:ℝ) = (c^2)⁻¹*c^2 := (inv_mul_cancel₀ (pow_ne_zero 2 hc.ne')).symm
        _ ≤ (c^2)⁻¹*(tj j)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have H (j : Option B) := omega_row_price d k (Z j) (Q j) C R hC (ae_of_all _ (hOU j))
  have hM (j : Option B) : θ j*(∫⁻ s,Z j s ∂μ) ≤ M :=
    le_iSup (fun j => θ j*(∫⁻ s,Z j s ∂μ)) j
  have hZ (j : Option B) : w j*(∫⁻ s,Z j s ∂μ) ≤ D*M := calc
    _ ≤ (D*θ j)*(∫⁻ s,Z j s ∂μ) := mul_le_mul_left (hθ j) _
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_right (hM j) _
  calc
    _ ≤ ∑ _j : Option B, (D*M+C*(D*M+R)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_add]
      apply add_le_add (hZ j)
      calc
        _ ≤ w j*(C*((∫⁻ s,Z j s ∂μ)+R)) := mul_le_mul_right (H j) _
        _ = C*(w j*(∫⁻ s,Z j s ∂μ)+w j*R) := by ring
        _ ≤ _ := mul_le_mul_right (add_le_add (hZ j) ((mul_le_mul_left (hw j) R).trans_eq (one_mul _))) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]

end
end ColdStartV13.ClockSurvivalUpperTable
