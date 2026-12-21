import ColdStartV13.VisitGaussianPhysicalBranch
import ColdStartV13.ComparisonTableRead

namespace ColdStartV13.VisitGaussianPhysicalExecutedRead
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame (Node)
open ColdStartV13.VisitProjectionWeights ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open Finset MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem acc (s : List (ℝ × VisitController.Result d)) :
    accumulate s=(s.map (fun a=>a.1 • a.2.value)).sum := by
  let f := fun (a : ℝ × VisitController.Result d)=>a.1 • a.2.value
  have h (z : Vec d) : s.foldl (fun z a=>z+f a) z = z+(s.map f).sum := by
    induction s generalizing z with
    | nil => simp
    | cons a s ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]
  exact (h 0).trans (zero_add _)

private theorem exec_task (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (l : List (Clock C.p)) :
    (execAt C g n X Z i l).task=.physical := by
  induction l with
  | nil => rfl
  | cons j l ih => exact ih

private theorem exec_fold (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (k : ℕ) (l : List (Clock C.p))
    (hl : l.length+k+1=C.k/2) :
    (visit C.q C.L g n k (execAt C g n X Z i l)).value =
      ForceTree.leaves (outputWeight C.p)
        (fun path=>g (execAt C g n X Z i path).row.center) k l := by
  induction k generalizing l with
  | zero => simp [visit,exec_task,ForceTree.leaves,ForceTree.fold]
  | succ k ih =>
    let cfg := execAt C g n X Z i l
    have hTask : cfg.task=.physical := exec_task C g n X Z i l
    have hk : C.k/2-(l.length+2)=k := by omega
    have hchild (j : Clock C.p) :
        outputCfg cfg (generatedTable C.q C.L g n k cfg) j=execAt C g n X Z i (j::l) := by
      simp only [execAt,hk,cfg]
    change (visit C.q C.L g n (k+1) cfg).value=_
    have hnd : cfg.task≠.decode := by rw [hTask];decide
    have hna : cfg.task≠.auxiliary := by rw [hTask];decide
    simp only [VisitController.visit,ite_eq_right hnd,ite_eq_right hna]
    rw [acc]
    simp only [List.map_map,Function.comp_def]
    change ((List.finRange ((2^C.p)^2+1)).map (fun j=>outputWeight C.p j •
      (visit C.q C.L g n k (outputCfg cfg (generatedTable C.q C.L g n k cfg) j)).value)).sum = _
    rw [←Fin.sum_univ_def,ForceTree.leaves_succ]
    apply sum_congr rfl
    intro j _
    rw [hchild j,ih (j::l) (by simp only [List.length_cons];omega)]

private theorem list_smul {A F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (xs : List A) (f : A→F) (a : ℝ) :
    (xs.map (fun j=>a • f j)).sum=a • (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons j js ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

private theorem frontier_fold {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : Node p→F) :
    ((frontier p n).map (fun j=>j.2 • f j.1)).sum =
      ((rootIndices p).map (fun i : Clock p=>fejer (gridN p) i.val •
        ForceTree.leaves (outputWeight p) (fun l=>f (i,l)) n [])).sum := by
  have hNext (s : List (TypedWeighted p)) (f : Node p→F) :
      ((nextNodes p s).map (fun j=>j.2 • f j.1)).sum =
      (s.map (fun j=>j.2 • ∑ i,outputWeight p i • f (j.1.1,i::j.1.2))).sum := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      have hNext : nextNodes p (j::s)=
          (localWeights p).map (fun i=>((j.1.1,i.1::j.1.2),j.2*i.2)) ++ nextNodes p s := rfl
      rw [hNext,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,List.map_map]
      have hRow :
          ((localWeights p).map (fun i=>(j.2*i.2) • f (j.1.1,i.1::j.1.2))).sum=
            j.2 • (∑ i,outputWeight p i • f (j.1.1,i::j.1.2)) := by
        simp only [mul_smul,list_smul,localWeights,List.map_map,Function.comp_def]
        rw [←Fin.sum_univ_def]
      exact congrArg (fun u : F=>u+_) hRow
  have hLeave (g : List (Clock p)→F) (k : ℕ) (l : List (Clock p)) :
      ForceTree.leaves (outputWeight p)
        (fun u=>∑ j,outputWeight p j • g (j::u)) k l =
      ForceTree.leaves (outputWeight p) g (k+1) l := by
    induction k generalizing l with
    | zero => exact (ForceTree.leaves_succ (outputWeight p) g 0 l).symm
    | succ k ih => simp only [ForceTree.leaves_succ,ForceTree.mean,ih]
  induction n generalizing f with
  | zero =>
    change (((rootNodes p).map (fun j=>j.2 • f j.1)).sum)=_
    simp only [rootNodes,List.map_map,Function.comp_def,ForceTree.leaves,ForceTree.fold]
  | succ k ih =>
    change ((nextNodes p (ComparisonTableRead.frontier p k)).map (fun j=>j.2 • f j.1)).sum=_
    rw [hNext]
    let G : Node p→F := fun a=>∑ i : Clock p,outputWeight p i • f (a.1,i::a.2)
    refine (ih G).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact congrArg (fun u : F=>fejer (gridN p) i.val • u) (hLeave (fun l=>f (i,l)) k [])

/-- The actual executable traverse reads exactly the typed frontier
used by the comparison projection, with their literal weights, at
the same native executed leaf centers. -/
theorem exact_read (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) :
    let k := C.k/2-1
    let read := fun j : Node C.p=>g (execAt C g n X Z j.1 j.2).row.center
    (physicalTraverse C.q C.L k (fun j=>X j) (fun j=>Z j) g n).value =
      ((frontier C.p k).map (fun j=>j.2 • read j.1)).sum := by
  intro k read
  rw [frontier_fold]
  let ch := (rootIndices C.p).map (fun i : Clock C.p=>
    (fejer (gridN C.p) i.val,visit C.q C.L g n k (initialCfg .physical (fun j=>X j) (fun j=>Z j) i)))
  change accumulate ch=_
  rw [acc]
  simp only [ch,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have hl : ([] : List (Clock C.p)).length+k+1=C.k/2 := by
    dsimp only [k,List.length_nil]
    have := C.k16
    omega
  exact congrArg (fun y=>fejer (gridN C.p) i • y) (exec_fold C g n X Z i k [] hl)

theorem exact_read_Lp (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) :
    let k := C.k/2-1
    (toLp 2 (physicalTraverse C.q C.L k (fun j=>X j) (fun j=>Z j) g n).value : E) =
      ((frontier C.p k).map (fun j=>j.2 • toLp 2 (g (execAt C g n X Z j.1.1 j.1.2).row.center))).sum := by
  intro k
  rw [exact_read C g n X Z]
  let fs := frontier C.p k
  change (toLp 2 ((fs.map (fun j=>j.2 • g (execAt C g n X Z j.1.1 j.1.2).row.center)).sum) : E)=
    (fs.map (fun j=>j.2 • toLp 2 (g (execAt C g n X Z j.1.1 j.1.2).row.center))).sum
  induction fs with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,WithLp.toLp_add,WithLp.toLp_smul,ih]

end
end ColdStartV13.VisitGaussianPhysicalExecutedRead
#print axioms ColdStartV13.VisitGaussianPhysicalExecutedRead.exact_read_Lp
