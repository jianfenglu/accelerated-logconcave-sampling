import ColdStartV13.VisitMeanForceRoutedPrice
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! Actual original parameters give a fixed polynomial coefficient
for the mean-force gain action. The proof never hides a dimension,
radius or inverse small length in the multiplicative constants. -/
namespace ColdStartV13.VisitMeanForceActionConstants
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForceRoutedPrice ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitScheduledInverseScore
noncomputable section
variable {d : ℕ}

theorem depth (C : Data d) : (C.k:ℝ) ≤ C.q⁻¹ := by
  have hk0 : C.k ≠ 0 := (lt_of_lt_of_le (by decide : 0<16) C.k16).ne'
  have hA : C.A ≠ 0 := by have := C.hA; omega
  have hkn : C.k ≤ C.n :=
    (Nat.le_self_pow hA C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hkb : C.k ≤ C.n^C.k := hkn.trans (Nat.le_self_pow hk0 C.n)
  unfold Data.q Precision.q
  rw [inv_inv]
  exact_mod_cast hkb

theorem leaf (C : Data d) {n : ℕ} (hn : n ≤ C.k) :
    leafPrice C.q n ≤ (2:ℝ)^77*(C.q⁻¹)^23 := by
  let Q := C.q⁻¹
  have hor : (n:ℝ) ≤ Q := (by exact_mod_cast hn : (n:ℝ)≤C.k).trans (depth C)
  have hQ : 1 ≤ Q := (show (1:ℝ) ≤ C.k by exact_mod_cast (show 1≤C.k by have := C.k16; omega)).trans (depth C)
  have h1 : 2+2*(n:ℝ) ≤ 4*Q := by linarith
  have h2 : 2*(n:ℝ)+1 ≤ 3*Q := by linarith
  calc
    _ = 96*(2*(n:ℝ)+1)*((2:ℝ)^30*Q^9)^2*(2+2*(n:ℝ))^4 := by
      unfold leafPrice firstC priceC Q
      ring
    _ ≤ 96*(3*Q)*((2:ℝ)^30*Q^9)^2*(4*Q)^4 := by gcongr
    _ = (73728:ℝ)*(2:ℝ)^60*Q^23 := by ring
    _ ≤ (2:ℝ)^77*Q^23 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity : 0≤Q^23)

theorem table_multiplier (C : Data d) {n : ℕ} (hn : n ≤ C.k) :
    4*(1+2*leafPrice C.q n)*((n:ℝ)+2) ≤ (2:ℝ)^86*(C.q⁻¹)^24 := by
  let Q := C.q⁻¹
  have hor : (n:ℝ) ≤ Q := (by exact_mod_cast hn : (n:ℝ)≤C.k).trans (depth C)
  have hQ : 1 ≤ Q := (show (1:ℝ) ≤ C.k by exact_mod_cast (show 1≤C.k by have := C.k16; omega)).trans (depth C)
  have hs : 1 ≤ (2:ℝ)^77*Q^23 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hQ)
  have h1 : 1+2*leafPrice C.q n ≤ 3*((2:ℝ)^77*Q^23) := by linarith [leaf C hn]
  have h2 : (n:ℝ)+2 ≤ 3*Q := by linarith
  calc
    _ ≤ 4*(3*((2:ℝ)^77*Q^23))*(3*Q) := by gcongr
    _ = (36:ℝ)*(2:ℝ)^77*Q^24 := by ring
    _ ≤ (2:ℝ)^86*Q^24 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity : 0≤Q^24)

end
end ColdStartV13.VisitMeanForceActionConstants
#print axioms ColdStartV13.VisitMeanForceActionConstants.table_multiplier
