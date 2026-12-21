import ColdStartV13.VisitStackProgramLinearRoutes
import ColdStartV13.VisitStackRoutedSmall

namespace ColdStartV13.VisitStackRootReadPart
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial slice of the physical source-read stack, even in a
long ancestry. Its local block cannot read any observed ancestor. -/
def rootRead : {n : ℕ}→Reads E n→E×E
  | 0, z=>z
  | _n+1, z=>rootRead z.1

theorem readInputs_root {n : ℕ} (P : Program E n) (x : E) (a b : Array E n) :
    rootRead (readInputs P x a b)=rootRead (readInputs P x a 0) := by
  induction P with
  | root r f => rfl
  | block P a₀ b₀ f ih => exact ih a.1 b.1

theorem Lb_root_zero {n : ℕ} (P : Program E n) (v : Array E n) :
    rootRead (Lb P v)=0 := by
  change rootRead (allReads P (0,0,v))=0
  rw [allReads_eq,readInputs_root,←allReads_eq]
  have he : allReads P (0,0,0)=0 := map_zero _
  rw [he]
  clear he P v
  induction n with
  | zero => rfl
  | succ n ih => exact ih

#print axioms Lb_root_zero
end
end ColdStartV13.VisitStackRootReadPart
