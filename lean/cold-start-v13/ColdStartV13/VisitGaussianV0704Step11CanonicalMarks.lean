import ColdStartV13.VisitGaussianV0704Step10PhysicalLaw

open private ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows
  from ColdStartV13.VisitGaussianOffTreeNativeCylinder
namespace ColdStartV13.VisitGaussianV0704Step11CanonicalMarks
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianV0704Step06JointCache ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitGaussianPhysicalLabels
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

open Classical in
theorem published_addresses (C : Data d) :
    (published C).map addr=(physicalWeights C.p (C.k/2)).map Prod.fst := by
  have h : C.k/2-1+1=C.k/2 := by have := C.k16;omega
  simpa only [published,h] using physical_order C.p (C.k/2-1)

open Classical in
theorem canonical_slot (C : Data d) (i : I C) :
    (pickSlot (C.k/2) (addr (nodeAt C i))).val=i.val+1 := by
  let L := published C
  let a := addr (nodeAt C i)
  let f := fun x : List (Edge C.p)=>decide (a=x)
  have h := published_addresses C
  have hFind := congrArg (List.findIdx f) h
  rw [List.findIdx_map,List.findIdx_map] at hFind
  have he : L.findIdx (f ∘ addr)=L.idxOf (nodeAt C i) := by
    unfold List.idxOf
    congr 1
    funext j
    change decide (a=addr j)=(j==nodeAt C i)
    rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq]
    exact eq_comm.trans addr_injective.eq_iff
  have hi : L.idxOf (nodeAt C i)=i.val := by
    exact List.get_idxOf (levels_nodup C.p (C.k/2-1)) i
  have he' : (physicalWeights C.p (C.k/2)).findIdx (f ∘ Prod.fst)=i.val := by
    rw [←hFind,he,hi]
  exact congrArg (·+1) he'

def restrict (C : Data d) (z : A C) : I C→E :=
  fun i=>readBlock (pickSlot (C.k/2) (addr (nodeAt C i))) z

/-- Read the same mark coordinates in the manuscript's canonical
independent comparison array. The spare root and terminal positions
are projected away, not replaced by other elementary noises. -/
theorem law (C : Data d) :
    MeasurePreserving (restrict C) (stdGaussian (A C))
      (Measure.pi (fun _ : I C=>γ)) := by
  let B := Fin (actualCount C.p (C.k/2))×Fin d
  let Q := I C × Fin d
  let coord : Q→B := fun ij=>(pickSlot (C.k/2) (addr (nodeAt C ij.1)),ij.2)
  have hc : Function.Injective coord := by
    intro i j h
    have hf : (pickSlot (C.k/2) (addr (nodeAt C i.1))).val=
        (pickSlot (C.k/2) (addr (nodeAt C j.1))).val := congrArg (fun q : B=>q.1.val) h
    rw [canonical_slot C,canonical_slot C] at hf
    have hg : i.2=j.2 := congrArg (fun q : B=>q.2) h
    exact Prod.ext (Fin.ext (Nat.add_right_cancel hf)) hg
  let flat := fun u : B→ℝ=>fun j : Q=>u (coord j)
  let vec := fun z : Q→ℝ=>fun j : I C=>(toLp 2 (fun k=>z (j,k)) : E)
  have hFlat : Measurable flat := measurable_pi_iff.mpr (fun j=>measurable_pi_apply (coord j))
  have hVec : Measurable vec := by
    apply measurable_pi_iff.mpr
    intro i
    exact (by fun_prop : Measurable (toLp 2 : Vec d→E)).comp
      (measurable_pi_iff.mpr (fun j=>measurable_pi_apply (i,j)))
  have hMap : (Measure.pi (fun _ : B=>gaussianReal 0 1)).map flat=
      Measure.pi (fun _ : Q=>gaussianReal 0 1) := by
    simpa only [flat,Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : B=>gaussianReal 0 1) hc)
  have hRes : Measurable (restrict C) :=
    measurable_pi_iff.mpr (fun i=>(readBlock (pickSlot (C.k/2) (addr (nodeAt C i)))).continuous.measurable)
  have hLp : Measurable (toLp 2 : (B→ℝ)→A C) := by fun_prop
  refine ⟨hRes,?_⟩
  rw [←map_pi_eq_stdGaussian,Measure.map_map hRes hLp]
  change (Measure.pi (fun _ : B=>gaussianReal 0 1)).map (vec ∘ flat)=_
  rw [←Measure.map_map hVec hFlat,hMap,ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows]

end
end ColdStartV13.VisitGaussianV0704Step11CanonicalMarks
#print axioms ColdStartV13.VisitGaussianV0704Step11CanonicalMarks.canonical_slot
#print axioms ColdStartV13.VisitGaussianV0704Step11CanonicalMarks.law
