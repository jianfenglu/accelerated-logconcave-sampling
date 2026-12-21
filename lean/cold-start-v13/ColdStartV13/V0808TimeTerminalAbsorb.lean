import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitTerminalOriginalCapDyadic
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0808TimeTerminalCompact
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped ENNReal
open private price_plus_one from ColdStartV13.VisitTerminalOriginalCapDyadic
noncomputable section
variable {d : ℕ}

/-- Manuscript scale, independent of sampled length and clock. -/
def cap (I K : ℝ≥0∞) : ℝ := 1+I.toReal+K.toReal

theorem cap_ge_one (I K : ℝ≥0∞) : 1≤cap I K := by
  unfold cap
  linarith [I.toReal_nonneg,K.toReal_nonneg]

theorem absorb (C : Data d) {j : ℕ} (hj : j≤38000)
    (I K : ℝ≥0∞) {M : ℝ} (hM : M≤(C.q⁻¹)^j*(cap I K)) :
    M+(2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*cap I K := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hc : 1≤cap I K := cap_ge_one _ _
  have hb : (C.q⁻¹)^j+1≤(2:ℝ)^(20*(C.L:ℝ)) :=
    price_plus_one (A:=C.A) (K:=C.k) (s:=C.s) rfl hA C.cut hj C.pars.2.2
  have hε : (2:ℝ)^(-4*(C.L:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (by have := Nat.cast_nonneg (α:=ℝ) C.L; linarith)
  calc
    _ ≤ (C.q⁻¹)^j*cap I K+1 := add_le_add hM hε
    _ ≤ ((C.q⁻¹)^j+1)*cap I K := by rw [add_mul,one_mul]; linarith only [hc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (zero_le_one.trans hc)

/-- One polynomial prices both fixed original measures; no cap on a
positive-length sharp average is substituted for a terminal bound. -/
theorem absorb_both (C : Data d) (I K : ℝ≥0∞) {M : ℝ}
    (hM : M ≤ 2*I.toReal +
      (2*((C.q⁻¹)^660*(1+K.toReal))+(C.q⁻¹)^106*K.toReal)) :
    M+(2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*cap I K := by
  let r := C.q⁻¹
  have hr : 2≤r := by
    exact (VisitTerminalOriginalCapDyadic.schedule (A:=C.A) (K:=C.k) (s:=C.s) rfl
      (by have := C.hA; omega) C.cut).1.trans' (by norm_num)
  have hr₁ : 1≤r := by linarith
  have hcap := cap_ge_one I K
  have hi : I.toReal≤cap I K := by unfold cap; linarith [K.toReal_nonneg]
  have hk : K.toReal≤cap I K := by unfold cap; linarith [I.toReal_nonneg]
  have hk' : 1+K.toReal≤cap I K := by unfold cap; linarith [I.toReal_nonneg]
  have hl : r^106≤r^660 := pow_le_pow_right₀ hr₁ (by decide)
  have h₁ : 1≤r^660 := one_le_pow₀ hr₁
  let A := r^660*cap I K
  have ha : cap I K≤A := le_mul_of_one_le_left (zero_le_one.trans hcap) h₁
  have hb : r^106*K.toReal≤A :=
    mul_le_mul hl hk K.toReal_nonneg (zero_le_one.trans h₁)
  have hc : r^660*(1+K.toReal)≤A :=
    mul_le_mul_of_nonneg_left hk' (zero_le_one.trans h₁)
  have h5 : (5:ℝ)≤r^3 := (by norm_num : (5:ℝ)≤2^3).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hr 3)
  apply absorb C (j:=663) (by decide)
  change M≤r^663*cap I K
  change M≤2*I.toReal+(2*(r^660*(1+K.toReal))+r^106*K.toReal) at hM
  calc
    _ ≤ 5*A := by linarith only [hM,hi,ha,hb,hc]
    _ ≤ r^3*A := mul_le_mul_of_nonneg_right h5 ((zero_le_one.trans hcap).trans ha)
    _ = _ := by dsimp [A]; rw [←mul_assoc,←pow_add]

end
end ColdStartV13.V0808TimeTerminalCompact
#assert_standard_axioms ColdStartV13.V0808TimeTerminalCompact.absorb
#assert_standard_axioms ColdStartV13.V0808TimeTerminalCompact.absorb_both
