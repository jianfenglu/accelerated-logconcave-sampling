import ColdStartV13.VisitTerminalRoughLagAggregate

namespace ColdStartV13.VisitTerminalRoughRowBank
open MeasureTheory
open scoped BigOperators ENNReal
universe u v
variable {N : Type u} {R L : Type v}

abbrev Fiber (R L : Type v) : Option N → Type v
  | none => R
  | some _ => L

instance [NormedAddCommGroup R] [NormedAddCommGroup L] (i : Option N) :
    NormedAddCommGroup (Fiber R L i) := by
  cases i
  · exact ‹NormedAddCommGroup R›
  · exact ‹NormedAddCommGroup L›

/-- Root and local marks keep their own actual dimensions. -/
def ofViews {Q : Type*} (root : Q → R) (loc : Q → N → L) (x : Q) :
    (j : Option N) → Fiber R L j
  | none => root x
  | some j => loc x j

theorem square_sum [Fintype N] [NormedAddCommGroup R] [NormedAddCommGroup L]
    {Q : Type*} (root : Q → R) (loc : Q → N → L) (x : Q) :
    ∑ j : Option N, ‖ofViews root loc x j‖^2 = ‖root x‖^2 + ∑ j : N, ‖loc x j‖^2 := by
  simp only [Fintype.sum_option, ofViews]

theorem measurable_rows [NormedAddCommGroup R] [NormedAddCommGroup L]
    {P Q : Type*} [MeasurableSpace P] (ν : Measure P) (O : P → Q)
    (root : Q → R) (loc : Q → N → L)
    (mr : AEStronglyMeasurable (root ∘ O) ν)
    (ml : ∀ j, AEStronglyMeasurable (fun x => loc (O x) j) ν) :
    ∀ j, AEStronglyMeasurable (fun x => ofViews root loc (O x) j) ν := by
  intro j
  cases j with
  | none => exact mr
  | some j => exact ml j

theorem paid_rows [NormedAddCommGroup R] [NormedAddCommGroup L]
    {P Q : Type*} [MeasurableSpace P] (ν : Measure P) (O : P → Q)
    (root : Q → R) (loc : Q → N → L) (B : ℝ≥0∞)
    (br : (∫⁻ x, ENNReal.ofReal (‖root (O x)‖^2) ∂ν) ≤ B)
    (bl : ∀ j, (∫⁻ x, ENNReal.ofReal (‖loc (O x) j‖^2) ∂ν) ≤ B) :
    ∀ j, (∫⁻ x, ENNReal.ofReal (‖ofViews root loc (O x) j‖^2) ∂ν) ≤ B := by
  intro j
  cases j with
  | none => exact br
  | some j => exact bl j

end ColdStartV13.VisitTerminalRoughRowBank
#print axioms ColdStartV13.VisitTerminalRoughRowBank.square_sum
#print axioms ColdStartV13.VisitTerminalRoughRowBank.measurable_rows
#print axioms ColdStartV13.VisitTerminalRoughRowBank.paid_rows
