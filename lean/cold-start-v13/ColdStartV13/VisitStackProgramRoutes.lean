import ColdStartV13.VisitStackScaledPath
import ColdStartV13.VisitStackRawObservedEquation

namespace ColdStartV13.VisitStackProgramRoutes
open ContinuousLinearMap ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledPath
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Array (E : Type*) : ℕ→Type _
  | 0 => E
  | n+1 => Array E n × (E×E)

def Reads (E : Type*) : ℕ→Type _
  | 0 => E×E
  | n+1 => Reads E n × (E×(E×E))

instance arrayNormed (n : ℕ) : NormedAddCommGroup (Array E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup E)
  | succ n _ => exact inferInstanceAs (NormedAddCommGroup (Array E n × (E×E)))

instance arraySpace (n : ℕ) : NormedSpace ℝ (Array E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedSpace ℝ E)
  | succ n _ => exact inferInstanceAs (NormedSpace ℝ (Array E n × (E×E)))

instance readsNormed (n : ℕ) : NormedAddCommGroup (Reads E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup (E×E))
  | succ n _ => exact inferInstanceAs (NormedAddCommGroup (Reads E n × (E×(E×E))))

instance readsSpace (n : ℕ) : NormedSpace ℝ (Reads E n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedSpace ℝ (E×E))
  | succ n _ => exact inferInstanceAs (NormedSpace ℝ (Reads E n × (E×(E×E))))

def pack : {n : ℕ}→E→Array E n→Tape E n
  | 0, x, a => (x,a)
  | _n+1, x, a => (pack x a.1,a.2)

def unpack : {n : ℕ}→Tape E n→Array E n
  | 0, a => a.2
  | _n+1, a => (unpack a.1,a.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem unpack_pack {n : ℕ} (x : E) (a : Array E n) : unpack (pack x a)=a := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih a.1) rfl

def readCorrection : {n : ℕ}→Program E n→Reads E n→Array E n
  | _, .root _ f, z => f z-z.2
  | _, .block P _ _ f, z => (readCorrection P z.1,f z.2-z.2.2)

def readInputs : {n : ℕ}→Program E n→E→Array E n→Array E n→Reads E n
  | _, .root .., x, a, _ => (x,a)
  | _, .block P _ _ _, x, a, b =>
      (readInputs P x a.1 b.1,(center P (pack x b.1),a.2))

theorem packed_chart_split {n : ℕ} (P : Program E n) (x : E) (a : Array E n) :
    let b := unpack (chart P (pack x a))
    chart P (pack x a)=pack x b := by
  intro b
  induction P with
  | root r f => rfl
  | @block n P r s f ih =>
    change (chart P (pack x a.1),f (center P (chart P (pack x a.1)),a.2)) =
      (pack x (unpack (chart P (pack x a.1))),f (center P (chart P (pack x a.1)),a.2))
    exact Prod.ext (ih a.1) rfl

/-- The exact original stacked array correction is evaluated on the
linear routed raw draws and the same observed ancestors. In particular
this is a simultaneous equation for the whole finite stack; there is
no independent replacement of an ancestor. -/
theorem original_array_equation {n : ℕ} (P : Program E n) (x : E) (a : Array E n) :
    let b := unpack (chart P (pack x a))
    b=a+readCorrection P (readInputs P x a b) := by
  intro b
  induction P with
  | root r f =>
    change f (x,a)=(show E from a)+(f (x,a)-(show E from a))
    abel
  | @block n P r s f ih =>
    have h := packed_chart_split P x a.1
    let first := unpack (chart P (pack x a.1))
    change (first,f (center P (chart P (pack x a.1)),a.2)) =
      (a.1+readCorrection P (readInputs P x a.1 first),
        a.2+(f (center P (pack x first),a.2)-a.2))
    rw [h]
    exact Prod.ext (ih a.1) (by dsimp only [first]; abel)

#print axioms original_array_equation
end
end ColdStartV13.VisitStackProgramRoutes
