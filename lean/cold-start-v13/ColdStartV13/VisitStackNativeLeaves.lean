import ColdStartV13.VisitStackMixedCorrection
import ColdStartV13.VisitStackInitialBankMatch
import ColdStartV13.VisitStackLocalBankMatch

namespace ColdStartV13.VisitStackNativeLeaves
open Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackMixedCorrection
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackInitialBankMatch
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

/-- The literal formulas of every primitive in a single actual
chronological path. A first derivative, curvature and Hessian
bound can now be paid on the *same* constructor used by the
physical chart, rather than by assuming an unrelated row bank. -/
inductive Realized (F : Frame p q L E) (hp : 1≤p) :
    {n : ℕ}→Radii n→Program E n→Prop
  | root (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (f : E×E→E)
      (hf : ∀ z,f z=z.2-∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve z.1 z.2 j)) :
      Realized F hp .root (.root (v/2) f)
  | append {n : ℕ} {R : Radii n} {P : Program E n} (hP : Realized F hp R P)
      (r : ℝ) (hr : 0<r) (hr1 : r≤1) (u : Times) (a b : ℝ) (f : E×(E×E)→E×E)
      (hf : ∀ z,f z=z.2+correction F hr hr1 u z.1 z.2) :
      Realized F hp (R.append r hr) (.block P a b f)

theorem root_primitive (F : Frame p q L E) (hp : 1≤p) (v : ℝ)
    (f : E×E→E)
    (hf : ∀ z,f z=z.2-∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve z.1 z.2 j))
    (z : E×E) :
    primitive (Radii.root) (.root (v/2) f) z=read F (v/2) false (twoBlock z) := by
  change f z-z.2=_
  rw [hf,physical_initial_read F hp]
  abel

theorem local_primitive (F : Frame p q L E) {n : ℕ} (R : Radii n) (P : Program E n)
    (r : ℝ) (hr : 0<r) (hr1 : r≤1) (u : Times) (a b : ℝ) (f : E×(E×E)→E×E)
    (hf : ∀ z,f z=z.2+correction F hr hr1 u z.1 z.2) (z : Reads E (n+1)) :
    (primitive (R.append r hr) (.block P a b f) z).2 =
      correction F hr hr1 u z.2.1 (r⁻¹ • z.2.2) := by
  change f (z.2.1,r⁻¹ • z.2.2)-r⁻¹ • z.2.2=_
  rw [hf]
  abel

#print axioms root_primitive
#print axioms local_primitive
end
end ColdStartV13.VisitStackNativeLeaves
