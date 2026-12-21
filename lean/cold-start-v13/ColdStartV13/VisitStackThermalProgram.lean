import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitStackNativeLeaves

namespace ColdStartV13.VisitStackThermalProgram
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScheduledReference
open ColdStartV13.VisitStackConditionalReference ColdStartV13.GaussianObservationTwo
open ColdStartV13.VisitShift
noncomputable section

variable {d : ℕ}
local notation "E" => Space d

/-- Unlike Realized (which fixes a chart primitive), this certificate
fixes the literal gain carried by each physical center and the
remaining heat radius of the same native path. -/
inductive Thermal : {n : ℕ} → Radii n → Program E n → ℝ → Prop
  | root (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) (f : E×E→E) :
      Thermal .root (.root t f) (Real.sqrt (1-t^2))
  | append {n : ℕ} {R : Radii n} {P : Program E n} {r : ℝ}
      (h : Thermal R P r) (hr : 0<r)
      (g h' : ℝ) (hg : g^2+h'^2<1) (f : E×(E×E)→E×E) :
      Thermal (R.append r hr) (.block P (r*g) (r*h') f) (r*noiseScale g h')

def spent : {n : ℕ} → Program E n → ℝ
  | _,.root t _ => t^2
  | _,.block P a b _ => spent P+a^2+b^2

theorem positive {n : ℕ} {R : Radii n} {P : Program E n} {r : ℝ}
    (h : Thermal R P r) : 0<r := by
  cases h with
  | root t ht f => exact Real.sqrt_pos.mpr (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  | append h hr g h' hg f =>
    rw [local_noise_scale]
    exact mul_pos hr (Real.sqrt_pos.mpr (by linarith))

/-- Exactly the remaining variance of the original total gains,
including the root and every intermediate/terminal local gain. -/
theorem remaining {n : ℕ} {R : Radii n} {P : Program E n} {r : ℝ}
    (h : Thermal R P r) : r^2=1-spent P := by
  induction h with
  | root t ht f =>
    exact Real.sq_sqrt (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  | @append n R P r h hr g h' hg f ih =>
    rw [local_noise_scale,mul_pow,radial,Real.sq_sqrt (by linarith [hg])]
    change r^2*(1-g^2-h'^2)=1-(spent P+(r*g)^2+(r*h')^2)
    rw [show spent P=1-r^2 from by linarith only [ih]]
    ring

/-- The center in the thermal reference is the same literal output
center read from the observed array, not an invariant-law copy. -/
theorem selected_heat {n : ℕ} {R : Radii n} {P : Program E n} {r : ℝ}
    (h : Thermal R P r) (μ : Measure E) (y : Tape E n) :
    heat μ r (center P y)=ColdStartV13.HeatEquation.density μ (1-spent P) (center P y) := by
  rw [heat_eq,remaining h]
end
end ColdStartV13.VisitStackThermalProgram
#print axioms ColdStartV13.VisitStackThermalProgram.positive
#print axioms ColdStartV13.VisitStackThermalProgram.remaining
#print axioms ColdStartV13.VisitStackThermalProgram.selected_heat
