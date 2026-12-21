import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.VisitNativeChronologicalBridge

/-! The exact contraction interface, separated from its chronological
ray proof so that same-side assembly can be checked independently. -/
namespace ColdStartV13.V0808GainChronologicalMultiplierCap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitNativeAugmentedTest (intoN)
open ColdStartV13.V0808GainNativeHighCostSplit (fixedMultiplier)
open scoped BigOperators
noncomputable section
variable {d h : ℕ}
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)

def Contract (C : Data d) (E : S C≃S C) : Prop :=
  let sr : Fin (M C.p h)→ℝ := physicalRadius C.q
  let hs := fun (k : Fin (M C.p h))=>(bounds C.frame k).1.ne'
  let R := (scale (d:=d) sr hs).toContinuousLinearMap
  ∀ (a : A C) (v : Fin (M C.p h)→ℝ), (∑i,(v i)^2≤4) →
    ∀x,‖intoN (fixedMultiplier E R a v) x‖≤1
end
end ColdStartV13.V0808GainChronologicalMultiplierCap
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMultiplierCap.Contract
