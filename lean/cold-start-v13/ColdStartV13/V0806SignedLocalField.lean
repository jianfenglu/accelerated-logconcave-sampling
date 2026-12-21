import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag
import ColdStartV13.VisitStackActualGainLag
import ColdStartV13.VisitStackPaidRiesz
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.ClockScheduledHstarPrice

/-! The literal original score test at a specified signed node.  This file only defines
the argument; the retained conditional mark identity and the integrated prices are separate
results about exactly these declarations. -/
namespace ColdStartV13.V0806SignedLocalObserved
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (insertPair)
open ColdStartV13.VisitStackActualGainLag (pairMark)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.ComparisonTableTree ColdStartV13.GibbsCurvature
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "S" C:max => State d (M (Data.p C) h)

def triple (C : Data d) (w : N C.p h) (g₁ g₂ : ℝ) (x : S C) : X×B :=
  let t := draw g₁ g₂ (VisitTerminalFullArrayPack.pack C.p h d x)
  (centerRay C.frame g₁ g₂ w.val t,actualW w.val t,actualG g₁ g₂ w.val t)

def cost (C : Data d) (w : N C.p h) (g₁ g₂ a b : ℝ) (E : S C≃S C)
    (θ : X→B≃ᵐB) (f : S C→ℝ) (y : S C) : ℝ≥0∞ :=
  let v := E.symm y
  let K := (fderiv ℝ f v).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  let r := radius C.q w.val.2.1 (rayPath w.val)
  let L := pairMark (gibbs (scaledPotential C.U C.a)) r a b θ (triple C w g₁ g₂ v) (K.comp (insertPair w))
  ENNReal.ofReal (∑i : Option Bool,‖pairPaid r L i‖^2)

end
end ColdStartV13.V0806SignedLocalObserved

#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.triple
#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.cost
#print axioms ColdStartV13.V0806SignedLocalObserved.cost
