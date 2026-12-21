import ColdStartV13.ModerateInitializationBudget
import ColdStartV13.ScheduledComparisonLaw

/-! The selected manuscript data and exact comparison frame, without
importing the separate higher-order price calculation. -/
namespace ColdStartV13.ClockScheduledHstarPrice
open MeasureTheory ProbabilityTheory Set
open VisitArrayConditioning ComparisonTableTree
open scoped ContDiff
noncomputable section

structure Data (D : ℕ) where
  A : ℕ
  cutoff : ℕ
  eps : ℝ
  κ : ℝ
  hA : 16*(cutoff+10)≤A
  hk : 1≤κ
  hku : κ≤Precision.size D eps ^ cutoff
  U : Space D→ℝ
  hU : ContDiff ℝ 1 U
  hsc : StrongConvexOn univ κ⁻¹ U
  hlip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖
  x₀ : Space D
  hmode : ∀ x,U x₀≤U x

namespace Data
variable {D : ℕ} (C : Data D)
def s := Precision.depthExponent C.A (Precision.size D C.eps)
def k := 2^C.s
def n := Precision.n C.A C.k
def p := C.s*C.A
def H := C.k/2
def L := Precision.bits C.A C.k C.s
def a := Precision.a C.A C.k
def q := Precision.q C.A C.k
theorem cut : C.A^2≤C.k := (Precision.selected_fit C.A _).1
theorem k16 : 16≤C.k := by have := C.cut; have := C.hA; nlinarith
theorem p1 : 1≤C.p := by
  have hk := C.k16
  have h : 1≤C.s := by
    by_contra! hn
    have hz : C.s=0 := by omega
    rw [k,hz,pow_zero] at hk
    omega
  have hA := C.hA
  exact Nat.mul_pos h (by omega)
theorem pars : 0<C.a ∧ C.a≤1 ∧ 1≤C.L :=
  let h := ModerateInitializationBudget.selected_start_parameters C.hA C.hk C.hku
  ⟨h.1,h.2.1,h.2.2.1⟩
def frame : Frame C.p C.q C.L (Space D) := ScheduledComparisonLaw.posteriorFrame
  (by have := C.hA;omega) C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode

end Data
end
end ColdStartV13.ClockScheduledHstarPrice
