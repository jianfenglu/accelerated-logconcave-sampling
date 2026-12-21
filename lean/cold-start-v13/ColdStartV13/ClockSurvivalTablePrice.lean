import ColdStartV13.VisitLengthOmega
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Finite-table summation in the actual survival bracket of §6.2. The weight of
the continuous initial row is its own squared clock time, so no time floor is
imposed on this row. Matrix/mark prices are nonnegative extended integrals. -/

namespace ColdStartV13.ClockSurvivalTablePrice
open MeasureTheory Set
open ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section

/-- The actual survival functional Ω written as a finite positive measure. -/
def survivalMeasure (d k : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo 0 hi)).withDensity (fun s => ENNReal.ofReal (timeWeight d k s))

theorem survivalMeasure_mass_le_one (d k : ℕ) :
    survivalMeasure d k univ ≤ 1 := by
  rw [survivalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : ℝ in Ioo 0 hi, (1 : ℝ≥0∞) := by
      apply lintegral_mono
      exact fun s => ENNReal.ofReal_le_one.mpr (timeWeight_le_one d k s)
    _ ≤ 1 := by simp [Real.volume_Ioo, hi]

/-- A pointwise-in-length priceOU certificate integrates without enlarging
the entropy tail: the actual survival mass is at most 1. -/
theorem omega_row_price (d k : ℕ) (Z Q : ℝ → ℝ≥0∞) (C R : ℝ≥0∞)
    (hC : C ≠ ⊤) (h : ∀ᵐ s ∂survivalMeasure d k, Q s ≤ C*(Z s+R)) :
    (∫⁻ s, Q s ∂survivalMeasure d k) ≤
      C*((∫⁻ s, Z s ∂survivalMeasure d k)+R) := by
  calc
    _ ≤ ∫⁻ s, C*(Z s+R) ∂survivalMeasure d k := lintegral_mono_ae h
    _ = C*((∫⁻ s, Z s ∂survivalMeasure d k) + R * survivalMeasure d k univ) := by
      rw [lintegral_const_mul' _ _ hC, lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ _ := by
      gcongr
      exact (mul_le_mul_right (survivalMeasure_mass_le_one d k) R).trans_eq (mul_one _)

/-- The complete finite-table aggregation step; the local OU inequality is
per row and per length, whereas the force maximum is only an integrated
quadratic-time bound. No almost-sure bound by that maximum is used. -/
theorem actual_survival_table_price {J : Type*} [Fintype J]
    (d k : ℕ) (Z Q : J → ℝ → ℝ≥0∞) (w t₂ : J → ℝ≥0∞)
    {C R D M : ℝ≥0∞} (hC : C ≠ ⊤)
    (hZ : ∀ j, AEMeasurable (Z j) (survivalMeasure d k))
    (hQ : ∀ j, AEMeasurable (Q j) (survivalMeasure d k))
    (hw : ∀ j, w j ≤ 1) (ht : ∀ j, w j ≤ D*t₂ j)
    (hOU : ∀ j, ∀ᵐ s ∂survivalMeasure d k, Q j s ≤ C*(Z j s+R))
    (hM : ∀ j, t₂ j*(∫⁻ s, Z j s ∂survivalMeasure d k) ≤ M) :
    (∫⁻ s, ∑ j, w j*(Z j s+Q j s) ∂survivalMeasure d k) ≤
      (Fintype.card J : ℝ≥0∞) * (D*M+C*(D*M+R)) := by
  classical
  let μ := survivalMeasure d k
  have hr (j : J) := omega_row_price d k (Z j) (Q j) C R hC (hOU j)
  have hz (j : J) : w j*(∫⁻ s, Z j s ∂μ) ≤ D*M := by
    calc
      _ ≤ (D*t₂ j)*(∫⁻ s, Z j s ∂μ) := mul_le_mul_left (ht j) _
      _ = D*(t₂ j*(∫⁻ s, Z j s ∂μ)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_right (hM j) _
  have hh (j : J) : (∫⁻ s, w j*(Z j s+Q j s) ∂μ) ≤ D*M+C*(D*M+R) := by
    rw [lintegral_const_mul'' (μ:=μ) (w j) (f:=fun s => Z j s+Q j s) ((hZ j).add (hQ j)), lintegral_add_right' (μ:=μ) _ (hQ j), mul_add]
    apply add_le_add (hz j)
    calc
      _ ≤ w j*(C*((∫⁻ s, Z j s ∂μ)+R)) := mul_le_mul_right (hr j) _
      _ = C*(w j*(∫⁻ s, Z j s ∂μ)+w j*R) := by ring
      _ ≤ _ := by
        apply mul_le_mul_right
        exact add_le_add (hz j) ((mul_le_mul_left (hw j) R).trans_eq (one_mul _))
  change (∫⁻ s, ∑ j, w j*(Z j s+Q j s) ∂μ) ≤ _
  rw [lintegral_finsetSum' (μ:=μ) (f:=fun j s => w j*(Z j s+Q j s)) Finset.univ (fun j _ => aemeasurable_const.mul ((hZ j).add (hQ j)))]
  calc
    _ ≤ ∑ _ : J, (D*M+C*(D*M+R)) := Finset.sum_le_sum (fun j _ => hh j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]


/-- The literal table contains discrete clocks of positive common floor c,
as well as one arbitrarily short initial time t. Its maximum is defined as a
supremum, not assumed as a bound on raw or pointwise-in-length energies. -/
theorem discrete_and_continuous_price {J : Type*} [Fintype J]
    (d k : ℕ) (Z Q : Option J → ℝ → ℝ≥0∞) (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1)
    (tj : J→ℝ) {c : ℝ} (hc : 0<c) (hj : ∀ j, c≤tj j)
    {C R : ℝ≥0∞} (hC : C≠⊤)
    (hZ : ∀ j, AEMeasurable (Z j) (survivalMeasure d k))
    (hQ : ∀ j, AEMeasurable (Q j) (survivalMeasure d k))
    (hOU : ∀ j, ∀ᵐ s ∂survivalMeasure d k, Q j s ≤ C*(Z j s+R)) :
    let μ := survivalMeasure d k
    let θ : Option J→ℝ≥0∞ := fun j => ENNReal.ofReal ((j.elim t tj)^2)
    let M := ⨆ j, θ j*(∫⁻ s, Z j s ∂μ)
    let D := ENNReal.ofReal (max 1 (c^2)⁻¹)
    (∫⁻ s, (∑ j : J, (Z (some j) s+Q (some j) s))+
      ENNReal.ofReal (t^2)*(Z none s+Q none s) ∂μ) ≤
      (Fintype.card (Option J) : ℝ≥0∞)*(D*M+C*(D*M+R)) := by
  classical
  intro μ θ M D
  let w : Option J→ℝ≥0∞ := fun j => j.elim (ENNReal.ofReal (t^2)) (fun _ => 1)
  have hD : 1≤D := ENNReal.one_le_ofReal.mpr (le_max_left _ _)
  have hw (j : Option J) : w j ≤ 1 := by
    cases j with
    | none => exact ENNReal.ofReal_le_one.mpr (by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)])
    | some j => exact le_rfl
  have hθ (j : Option J) : w j ≤ D*θ j := by
    cases j with
    | none =>
      change ENNReal.ofReal (t^2) ≤ D*ENNReal.ofReal (t^2)
      simpa only [one_mul] using mul_le_mul_left hD (ENNReal.ofReal (t^2))
    | some j =>
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (c^2)⁻¹)*ENNReal.ofReal ((tj j)^2)
      rw [←ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
      have hs : c^2 ≤ (tj j)^2 := pow_le_pow_left₀ hc.le (hj j) 2
      calc
        (1:ℝ) = (c^2)⁻¹*c^2 := (inv_mul_cancel₀ (pow_ne_zero 2 hc.ne')).symm
        _ ≤ (c^2)⁻¹*(tj j)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hM (j : Option J) : θ j*(∫⁻ s, Z j s ∂μ) ≤ M :=
    le_iSup (fun h => θ h*(∫⁻ s, Z h s ∂μ)) j
  have h := actual_survival_table_price d k Z Q w θ hC hZ hQ hw hθ hOU hM
  simpa only [Fintype.sum_option,w, Option.elim_none, Option.elim_some, one_mul,
    add_comm (ENNReal.ofReal (t^2)*_)] using h

end
end ColdStartV13.ClockSurvivalTablePrice
