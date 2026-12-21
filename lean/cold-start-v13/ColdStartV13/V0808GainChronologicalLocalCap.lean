import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLocalMoment
import ColdStartV13.VisitCoefficientPhysicalDyadic

/-! Spend the selected chronological path length twice (finite sum and
vector square), still inside the original ε₀⁴ fixed fresh tariff.
No all-tree cardinal or unrelated moderate-length charge is used. -/
namespace ColdStartV13.V0808GainChronologicalLocalCap
open MeasureTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base list_budget)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum)
open ColdStartV13.V0808GainChronologicalLocalCost (localCost)
open scoped ENNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d

theorem count_le (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (hn : n≤C.H) : (n:ℝ)≤base C := by
  have hH : C.H≤C.k := by
    change C.k/2≤C.k
    exact Nat.div_le_self _ _
  have hL : C.k≤C.L := by
    change C.k≤C.k^2*C.p
    have hk : 1≤C.k := by have := C.k16; omega
    have h₁ : C.k≤C.k^2 := by nlinarith
    exact h₁.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (C.k^2) C.p1)
  have hR : (n:ℝ)≤C.L := by exact_mod_cast (hn.trans (hH.trans hL))
  exact hR.trans (list_budget C i a).2.2.1

theorem actual {Y : Type*} [MeasurableSpace Y] (C : Data d)
    (i : Root C.p) (a : Prefix C.p C.H) (hn : n≤C.H)
    (Γ : Measure Y) (K : ReadIdx n→Y→X) (hK : ∀ j,Measurable (K j))
    (hPay : localCost K Γ≤(n:ℝ≥0∞)*ENNReal.ofReal ((base C)⁻¹^8)) :
    (∫⁻ y,ENNReal.ofReal (‖localSum (fun j=>K j y)‖^2) ∂Γ)≤
      ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
  let β := base C
  have hβ₂ : 2≤β := (list_budget C i a).1
  have hβ : 0<β := by linarith
  have hβ' : (0:ℝ)≤β := hβ.le
  have hN : (n:ℝ≥0∞)≤ENNReal.ofReal β := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (count_le C i a hn)
  have he : Precision.ε₀ C.A C.k=β⁻¹ := by
    rw [Precision.ε₀_dyadic C.k16 (s:=C.s) rfl]
    rfl
  have hE : β⁻¹^6≤β⁻¹^4 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hβ') (inv_le_one_of_one_le₀ (by linarith)) (by decide)
  calc
    _ ≤ (n:ℝ≥0∞)*localCost K Γ := V0808GainChronologicalLocalMoment.actual Γ K hK
    _ ≤ ENNReal.ofReal β*(ENNReal.ofReal β*ENNReal.ofReal (β⁻¹^8)) :=
      mul_le_mul' hN (hPay.trans (mul_le_mul' hN le_rfl))
    _ = ENNReal.ofReal (β*(β*β⁻¹^8)) := by
      rw [ENNReal.ofReal_mul hβ',ENNReal.ofReal_mul hβ']
    _ = ENNReal.ofReal (β⁻¹^6) := by
      congr 1
      field_simp [hβ.ne']
    _ ≤ _ := by rw [he]; exact ENNReal.ofReal_le_ofReal hE

end
end ColdStartV13.V0808GainChronologicalLocalCap
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLocalCap.actual
#print axioms ColdStartV13.V0808GainChronologicalLocalCap.actual
