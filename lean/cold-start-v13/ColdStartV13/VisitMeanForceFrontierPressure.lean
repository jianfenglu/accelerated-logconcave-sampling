import ColdStartV13.VisitMeanForcePhysicalPaidLeaf
import ColdStartV13.VisitMeanForceWeightedHeatCore
import Mathlib.Basic.ENNReal.BigOperators

namespace ColdStartV13.VisitMeanForceFrontierPressure
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.VisitMeanForcePressureGeometry (prior rootOf)
open ColdStartV13.VisitMeanForcePhysicalPaidLeaf (unitSlope)
open ColdStartV13.HeatFlowVelocity ColdStartV13.ScoreAlgebra ColdStartV13.ShiftedPlaneAlgebra
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def mean (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) (x : X) (S : ℝ) : X :=
  ∑ i : Index C.p (C.H-1),weight i • unitSlope C ζ μ (rootOf i) (entry i).1.2 x S

def pressure (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X)
    (x : X) (S ξ : ℝ) : ℝ≥0∞ :=
  let P := heatPotential (prior C) 1
  ENNReal.ofReal (ξ*forceGap P x (gradient P x) (mean C ζ μ x S) ξ)

/-- Original Fejér and Clenshaw--Curtis weights are applied at the
same literal center laws. Pointwise upper bounds may be ∞; no
measurable selection of couplings is required at any leaf. -/
theorem actual (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) (x : X) (S : ℝ)
    {ξ : ℝ} (hξ : 0<ξ) (B : Index C.p (C.H-1)→ℝ≥0∞)
    (hB : ∀i, let P := heatPotential (prior C) 1
      ENNReal.ofReal (ξ*forceGap P x (gradient P x) (unitSlope C ζ μ (rootOf i) (entry i).1.2 x S) ξ)≤B i) :
    pressure C ζ μ x S ξ≤∑i,ENNReal.ofReal (weight i)*B i := by
  classical
  let I := Index C.p (C.H-1)
  let P := heatPotential (prior C) 1
  let q := fun i:I=>unitSlope C ζ μ (rootOf i) (entry i).1.2 x S
  let G := fun i:I=>forceGap P x (gradient P x) (q i) ξ
  have hW (i : I) : 0≤weight i := VisitMeanForcePhysicalFrontier.weight_nonneg i
  have hM : ∑i:I,weight i=1 := VisitMeanForcePhysicalFrontier.mass C.p1
  have hDom (i : I) : finiteConjugate P (q i) :=
    VisitMeanForcePressureGeometry.terminal_finite C (q i)
  have hG (i : I) : 0≤G i := by
    have hFen := le_csSup (hDom i) (Set.mem_range_self x)
    change inner ℝ (q i) x-P x≤sSup (Set.range (fun y:X=>inner ℝ (q i) y-P y)) at hFen
    have hSq : 0≤‖q i-gradient P x‖^2/(2*ξ) := by positivity
    unfold G forceGap
    linarith only [hFen,hSq]
  have hGap := (VisitMeanForceWeightedGap.weighted P x (gradient P x) hξ weight hW hM q hDom).2
  have hPrice : ∀i:I,0≤weight i*(ξ*G i) :=
    fun i=>mul_nonneg (hW i) (mul_nonneg hξ.le (hG i))
  calc
    pressure C ζ μ x S ξ ≤ ENNReal.ofReal (ξ*∑i:I,weight i*G i) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGap hξ.le)
    _ = ENNReal.ofReal (∑i:I,weight i*(ξ*G i)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑i:I,ENNReal.ofReal (weight i)*B i := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>hPrice i)]
      apply Finset.sum_le_sum
      intro i _
      rw [ENNReal.ofReal_mul (hW i)]
      exact mul_le_mul' le_rfl (hB i)

#print axioms actual
end
end ColdStartV13.VisitMeanForceFrontierPressure
