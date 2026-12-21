import ColdStartV13.VisitStackPureGlobalFirst

namespace ColdStartV13.VisitStackDiscreteCurvatureUnique
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitStackPureGlobalFirst
open ColdStartV13.VisitLocalAugmentedReadoutJets
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

set_option maxHeartbeats 1100000 in
/-- The actual reference square mass sees only the cube's comparison
solutions, so the choice of final force read does not replace a
Hessian site. -/
theorem localGram_clock_independent (F : Frame p q L E) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (μ : Measure E) (u v : Times) (z : E×(E×E)) :
    localGram F hr hr1 μ u z=localGram F hr hr1 μ v z := by
  simp only [localGram,physicalReadRows]

theorem discreteH_unique (F : Frame p q L E) (μ : Measure E) {n : ℕ} {R : Radii n}
    {H₁ H₂ : Reads E n→E→ℝ} (h₁ : DiscreteH F μ R H₁) (h₂ : DiscreteH F μ R H₂) :
    H₁=H₂ := by
  induction h₁ with
  | root => cases h₂; rfl
  | @append n R H hh r hr hr1 u ih =>
    cases h₂ with
    | append hh' _ _ _ =>
      funext z w
      exact congrArg₂ (fun a b : ℝ=>a+b)
        (congrFun (congrFun (ih hh') z.1) w)
        (congrArg (fun M : E→L[ℝ]E→L[ℝ]ℝ=>M w w)
          (localGram_clock_independent F hr hr1 μ _ _ z.2))

#print axioms discreteH_unique
end
end ColdStartV13.VisitStackDiscreteCurvatureUnique
