import ColdStartV13.VisitStackArrayScale
import ColdStartV13.VisitStackProgramLinearRoutes
import ColdStartV13.VisitStackArrayRows

namespace ColdStartV13.VisitStackScalarColumn
open ContinuousLinearMap
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledExtension ColdStartV13.VisitStackArrayRows
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the literal scalar coefficients of the original center
formula enter a routed column. Primitive nonlinearities are not
used by these linear read maps. -/
def scalarProgram : {n : ℕ}→Program E n→Program ℝ n
  | _, .root a _ => .root a Prod.snd
  | _, .block P a b _ => .block (scalarProgram P) a b Prod.snd

def colArray : {n : ℕ}→Array ℝ n→E→Array E n
  | 0, c, z=>(show ℝ from c) • z
  | _n+1, c, z=>(colArray c.1 z,(c.2.1 • z,c.2.2 • z))

def colReads : {n : ℕ}→Reads ℝ n→E→Reads E n
  | 0, c, z=>(c.1 • z,c.2 • z)
  | _n+1, c, z=>(colReads c.1 z,(c.2.1 • z,c.2.2.1 • z,c.2.2.2 • z))

theorem forward_column {n : ℕ} (R : Radii n) (c : Array ℝ n) (z : E) :
    forward R (colArray c z)=colArray (forward R c) z := by
  induction R with
  | root => rfl
  | @append n R r hr ih =>
    change (forward R (colArray c.1 z),(r • (c.2.1 • z),r • (c.2.2 • z))) =
      (colArray (forward R c.1) z,((r*c.2.1) • z,(r*c.2.2) • z))
    rw [ih,smul_smul,smul_smul]

theorem center_column {n : ℕ} (P : Program E n) (x : ℝ) (c : Array ℝ n) (z : E) :
    center P (pack (x • z) (colArray c z)) =
      (center (scalarProgram P) (pack x c)) • z := by
  induction P with
  | root a f =>
    let k : ℝ := c
    change x • z+a • (k • z)=(x+a*k) • z
    rw [smul_smul,add_smul]
  | @block n P a b f ih =>
    change center P (pack (x • z) (colArray c.1 z))+a • (c.2.1 • z)+b • (c.2.2 • z)=
      (center (scalarProgram P) (pack x c.1)+a*c.2.1+b*c.2.2) • z
    rw [ih,smul_smul,smul_smul,add_smul,add_smul]

/-- The original past-observed route applied to the actual Gaussian
column tests that same spatial z in every primitive slot. This
identity includes the real center coefficients of every ancestor. -/
theorem reads_column {n : ℕ} (P : Program E n) (x : ℝ) (a b : Array ℝ n) (z : E) :
    readInputs P (x • z) (colArray a z) (colArray b z) =
      colReads (readInputs (scalarProgram P) x a b) z := by
  induction P with
  | root r f => rfl
  | @block n P r s f ih =>
    change (readInputs P (x • z) (colArray a.1 z) (colArray b.1 z),
      (center P (pack (x • z) (colArray b.1 z)),a.2.1 • z,a.2.2 • z)) =
      (colReads (readInputs (scalarProgram P) x a.1 b.1) z,
        ((center (scalarProgram P) (pack x b.1)) • z,a.2.1 • z,a.2.2 • z))
    rw [ih,center_column]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scalar_weights {n : ℕ} (P : Program E n) (h : weightsOk P) :
    weightsOk (scalarProgram P) := by
  induction P with
  | root a f => exact h
  | block P a b f ih => exact ⟨ih h.1,h.2⟩

theorem row_column {n : ℕ} (i : Idx n) (c : Array ℝ n) (z : E) :
    read i (colArray c z)=read i c • z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i with
    | inl i => exact ih i c.1
    | inr b => cases b <;> rfl

/-- The Euclidean bound on the retained scalar column dominates
each scalar route component without introducing d. -/
theorem column_component {n : ℕ} (i : Idx n) (c : Array ℝ n) (z : E) :
    ‖read i (colArray c z)‖≤‖c‖*‖z‖ := by
  rw [row_column,norm_smul]
  exact mul_le_mul_of_nonneg_right (read_le i c) (norm_nonneg _)

#print axioms reads_column
#print axioms column_component
end
end ColdStartV13.VisitStackScalarColumn
