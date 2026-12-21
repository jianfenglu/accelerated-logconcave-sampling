import ColdStartV13.VisitStackDiscreteCurvatureCap
import ColdStartV13.VisitStackInitialOnlyAdjoint
import ColdStartV13.VisitStackRootReadPart
import ColdStartV13.VisitStackPhysicalJetField

namespace ColdStartV13.VisitStackInitialCurvatureLink
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackRootReadPart ColdStartV13.VisitStackInitialOnlyAdjoint
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitStackPureLocalRowPrice
noncomputable section
variable {d p n : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

theorem root_of_inputs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Program X n) (x : X) (a b : Array X n) :
    rootRead (readInputs P x a b)=(x,read (rootIdx n) a) := by
  induction P with
  | root r f => rfl
  | block P g c f ih => exact ih a.1 b.1

theorem root_of_forward {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : Radii n) (a : Array X n) :
    read (rootIdx n) (forward R a)=read (rootIdx n) a := by
  induction R with
  | root => rfl
  | append R r hr ih => exact ih a.1

theorem native_read_root (R : Radii n) (P : Program E n) (x : E) (a : Array E n) :
    rootRead (nativeRead R P (x,a))=(x,read (rootIdx n) a) := by
  let C := scaled R P
  let S : Array E n→L[ℝ]Array E n := forward R
  have hEq : nativeRead R P (x,a)=readInputs C x (S a) (S (observedArray P (x,a))) := by
    change Lx C x+La C (S a)+Lb C (S (observedArray P (x,a)))=_
    exact (routed_exact C x (S a) (S (observedArray P (x,a)))).symm
  rw [hEq,root_of_inputs,root_of_forward]

/-- Every actual continuous or ancestral curvature table starts
with the same root Gram energy; all appended terms are nonnegative. -/
theorem native_discrete_dominates_root {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hq : 0<q) (hq' : q≤1/2) (hL : 2≤L)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L E)
    {R : Radii n} {H : Reads E n→E→ℝ}
    (hD : DiscreteH F (gibbs (scaledPotential U a)) R H) (x : Reads E n) (w : E) :
    initialGram F (gibbs (scaledPotential U a)) (rootRead x) w w≤H x w := by
  induction hD with
  | root => exact le_rfl
  | @append n R H hD r hr hr1 u ih =>
    change _≤H x.1 w+localGram F hr hr1 (gibbs (scaledPotential U a)) u x.2 w w
    exact (ih x.1).trans (le_add_of_nonneg_right
      (local_nonneg hk ha hr hr1 hq hq' hL hU hsc hLip x₀ hmode F u x.2 w))

#print axioms native_read_root
#print axioms native_discrete_dominates_root
end
end ColdStartV13.VisitStackInitialCurvatureLink
