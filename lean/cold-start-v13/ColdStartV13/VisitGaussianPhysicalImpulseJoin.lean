import ColdStartV13.VisitGaussianPhysicalExecutedRead
import ColdStartV13.VisitGaussianPhysicalFrontierRMS

namespace ColdStartV13.VisitGaussianPhysicalImpulseJoin
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianPhysicalExecutedRead ColdStartV13.VisitGaussianPhysicalFrontierRMS
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame (Node)
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def actualImpulse {Ω : Type} (C : Data d) (g : Vec d→Vec d) (n : Ω→Noise C.p d)
    (b : ℝ) (X P Z : Ω→E) (u : Ω) : E :=
  P u-b • toLp 2 (physicalTraverse C.q C.L (C.k/2-1)
    (fun i=>X u i) (fun i=>Z u i) g (n u)).value

def compareImpulse {Ω : Type} (C : Data d) (B : ClockBank d) (n : Ω→Noise C.p d)
    (b : ℝ) (X P Z : Ω→E) (u : Ω) : E :=
  ComparisonTableRead.impulse C.frame (C.k/2-1) b (X u) (P u) (Z u)
    (Wmap C B (n u) (X u) (Z u)) (Gmap C (n u))

/-- At fixed X,P,s, the actual and comparison impulses use exactly the
same realized elementary tape. This is the smallest last join before
Gaussian smoothing: a native terminal bound gives |b| times that RMS,
with no dependence on the count of physical or reference visits. -/
theorem actual {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (C : Data d)
    (B : ClockBank d) (g : Vec d→Vec d) (n : Ω→Noise C.p d)
    (b : ℝ) (X P Z : Ω→E) {e : ℝ}
    (h : ∀ j∈frontier C.p (C.k/2-1),
      let f := fun u=>toLp 2 (g (execAt C g (n u) (X u) (Z u) j.1.1 j.1.2).row.center)-
        C.frame.physicalForce (X u) (Z u) (Wmap C B (n u) (X u) (Z u)) (Gmap C (n u)) j.1.1 j.1.2
      MemLp f 2 μ ∧ rms μ f≤e) :
    let f := fun u=>actualImpulse C g n b X P Z u-compareImpulse C B n b X P Z u
    MemLp f 2 μ ∧ rms μ f≤|b| *e := by
  intro f
  let Y := fun (j : Node C.p) u=>toLp 2 (g (execAt C g (n u) (X u) (Z u) j.1 j.2).row.center)
  let Q := fun (j : Node C.p) u=>C.frame.physicalForce (X u) (Z u)
      (Wmap C B (n u) (X u) (Z u)) (Gmap C (n u)) j.1 j.2
  let err := fun u=>((frontier C.p (C.k/2-1)).map (fun j=>j.2 • Y j.1 u)).sum-
      ((frontier C.p (C.k/2-1)).map (fun j=>j.2 • Q j.1 u)).sum
  have hE : MemLp err 2 μ ∧ rms μ err≤e :=
    VisitGaussianPhysicalFrontierRMS.leaf C.p (C.k/2-1) C.p1 μ Y Q h
  have hr : f=(-b) • err := by
    funext u
    unfold f actualImpulse compareImpulse ComparisonTableRead.impulse
    rw [exact_read_Lp C g (n u) (X u) (Z u)]
    simp only [ComparisonTableRead.readForce,err,Y,Q,Pi.smul_apply,neg_smul,smul_sub]
    abel
  rw [hr]
  refine ⟨hE.1.const_smul _,?_⟩
  have he := lpNorm_const_smul (-b) (f:=err) (μ:=μ) (p:=2)
  change rms μ ((-b) • err) = ‖-b‖ * rms μ err at he
  rw [he,Real.norm_eq_abs,abs_neg]
  exact mul_le_mul_of_nonneg_left hE.2 (abs_nonneg _)
end
end ColdStartV13.VisitGaussianPhysicalImpulseJoin
#print axioms ColdStartV13.VisitGaussianPhysicalImpulseJoin.actual
