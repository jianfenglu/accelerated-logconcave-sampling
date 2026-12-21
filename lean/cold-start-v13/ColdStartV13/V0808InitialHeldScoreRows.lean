import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectHeldFalseSquare
import ColdStartV13.V0808DirectPhysicalRows

/-! Literal both-sign scalar equality before any integration. -/
namespace ColdStartV13.V0808InitialHeldScoreIdentity
open MeasureTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808DirectPhysicalRows (lag)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def square (C : Data d) (t s : ℝ) (q : X×(X×X)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖paid C t s q.1 q.2.1 q.2.2‖^2+‖lag C t q.1 s q.2.1 q.2.2‖^2)

end
end ColdStartV13.V0808InitialHeldScoreIdentity

namespace ColdStartV13.V0808InitialHeldScoreRows
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808DirectPhysicalRows (lag)
open ColdStartV13.V0808InitialHeldScoreIdentity (square)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

abbrev Tape (C : Data d) := ArraySpace (Total C.p C.H+1) d

def column (C : Data d) (ζ : Reduction C.p C.H) (s p : ℝ) :
    Fin (Total C.p C.H+1)→ℝ := full (gain p) (retained C.p C.H ζ s)

def tapeLaw (C : Data d) (μ : Measure X) (ζ : Reduction C.p C.H) (s p : ℝ) :
    Measure (Tape C) := (sourceRetainedJoint μ (axis (gain p) (column C ζ s p)) (gain p)).fst

def readZ (C : Data d) (μ : Measure X) (ζ : Reduction C.p C.H) (s p : ℝ) (y : Tape C) : X :=
  z μ (gain p) (normalizedRead (gain p) (column C ζ s p) y)

def read (C : Data d) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H)
    (s p : ℝ) (y : Tape C) : Q :=
  (x,(readBlock 0 y,readZ C μ ζ s p y))

def row (C : Data d) (t : ℝ) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H)
    (s p : ℝ) (y : Tape C) (k : Bool×Fin d) : ℝ :=
  residual μ (gain p) (column C ζ s p) (bareScore C t x k) (scoreN C t x k) y

def rawSquare (C : Data d) (t : ℝ) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H)
    (s p : ℝ) (y : Tape C) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ k : Bool×Fin d,(row C t μ x ζ s p y k)^2)

private theorem sum_eq (r : Bool×Fin d→ℝ) (u v : X)
    (hf : ∀i,r (false,i)=u i) (ht : ∀i,r (true,i)=v i) :
    (∑ k,(r k)^2)=‖u‖^2+‖v‖^2 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,EuclideanSpace.real_norm_sq_eq,hf,ht,add_comm]

private theorem slot_eq (C : Data d) (y : Tape C) :
    zslot C y=readBlock (0:Fin (Total C.p C.H+1)) y := by
  have hj : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 :=
    Fin.ext (by simp)
  exact congrArg (fun j : Fin (Total C.p C.H+1)=>readBlock j y) hj

theorem point (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (μ : Measure X)
    [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) (s : ℝ)
    {p : ℝ} (hp : 10≤p) (y : Tape C) :
    rawSquare C t μ x ζ s p y=square C t s (read C μ x ζ s p y) := by
  let w := zslot C y
  let Z := readZ C μ ζ s p y
  let r := row C t μ x ζ s p y
  have hf : ∀ i : Fin d,r (false,i)=paid C t s x w Z i :=
    fun i=>V0808DirectHeldFalseSquare.row C ht μ x ζ s hp y i
  have ht' : ∀ i : Fin d,r (true,i)=lag C t x s w Z i :=
    (V0808DirectPhysicalRows.actual C ht μ x ζ s hp y).1
  have hread : (x,(w,Z))=read C μ x ζ s p y :=
    Prod.ext rfl (Prod.ext (slot_eq C y) rfl)
  calc
    rawSquare C t μ x ζ s p y = square C t s (x,(w,Z)) :=
      congrArg ENNReal.ofReal (sum_eq r (paid C t s x w Z) (lag C t x s w Z) hf ht')
    _ = _ := congrArg (square C t s) hread
end
end ColdStartV13.V0808InitialHeldScoreRows
#assert_standard_axioms ColdStartV13.V0808InitialHeldScoreRows.point
#print axioms ColdStartV13.V0808InitialHeldScoreRows.point
