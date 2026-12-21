import ColdStartV13.VisitCoefficientMaterialBill

namespace ColdStartV13.VisitCoefficientPrecisionCeiling
open Set MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientScaledPricing
noncomputable section
variable {d : ℕ}

def cap (C : Data d) := 120*(C.q⁻¹)^3

theorem ceiling (C : Data d) {p : ℝ} (hp : p≤endPoint C.L+6) : 1+p+3≤cap C := by
  let b : ℝ := (C.n:ℝ)^C.k
  have hk0 : C.k≠0 := (lt_of_lt_of_le (by decide : 0<16) C.k16).ne'
  have hA : 1≤C.A := by have := C.hA;omega
  have hkn : C.k≤C.n :=
    (Nat.le_self_pow (by omega : C.A≠0) C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hn : 1≤C.n := (show 1≤C.k by have := C.k16;omega).trans hkn
  have hkb : C.k≤C.n^C.k := hkn.trans (Nat.le_self_pow hk0 C.n)
  have hb : 1≤b := one_le_pow₀ (by exact_mod_cast hn)
  have hb3 : 1≤b^3 := one_le_pow₀ hb
  have hL : (C.L:ℝ)≤b^3 := by
    change (C.L:ℝ)≤((C.n:ℝ)^C.k)^3
    exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut).trans (Nat.pow_le_pow_left hkb 3)
  have hq : C.q⁻¹=b := by unfold Data.q b Precision.q Data.n;rw [inv_inv]
  rw [cap,hq]
  unfold endPoint at hp
  linarith

theorem bracket (C : Data d) : ∀ᵐ p ∂bracketMeasure C.L,1+max 10 p+3≤cap C := by
  have hh : ∀ᵐ p ∂bracketMeasure (C.L:ℝ),p∈Ioc (10:ℝ) (endPoint C.L) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hh] with p hp
  rw [max_eq_right hp.1.le]
  exact ceiling C (by linarith [hp.2])

theorem scaled (C : Data d) {p χ : ℝ} (hp : p≤endPoint C.L+6) (qMark : ℝ) :
    VisitCoefficientScaledPricing.scale qMark C.a p χ≤4*qMark^2*cap C*χ^2*C.a := by
  unfold VisitCoefficientScaledPricing.scale
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ceiling C hp) (by positivity)) (sq_nonneg _)) C.pars.1.le
end
end ColdStartV13.VisitCoefficientPrecisionCeiling
#print axioms ColdStartV13.VisitCoefficientPrecisionCeiling.ceiling
#print axioms ColdStartV13.VisitCoefficientPrecisionCeiling.bracket
