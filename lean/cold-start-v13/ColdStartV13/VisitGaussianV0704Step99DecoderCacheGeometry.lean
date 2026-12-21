import ColdStartV13.VisitDecoderArithmeticCore
import ColdStartV13.ComparisonPhysicalDraws

namespace ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.ComparisonTableTree.Frame (nodePath)
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitArrayConditioning
noncomputable section
variable {p : ℕ}

def pathAt (p j : ℕ) : List (Edge p) := nodePath (firstRoot p) (List.replicate j (0:Clock p))

private theorem get_path (a : List (Edge p)) {n j : ℕ} (h : j<n) :
    (decoderPaths a n)[j]'(by rwa [decoderPaths_length])=List.replicate j (.output 0)++a := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [decoderPaths,List.getElem_cons_succ,List.replicate_succ',List.append_assoc,
        List.singleton_append] using ih (.output 0::a) (Nat.lt_of_succ_lt_succ h)

private theorem pathAt_eq (p j : ℕ) :
    pathAt p j=List.replicate j (.output 0)++[.root (firstRoot p).val] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold pathAt at ih ⊢
    simp only [List.replicate_succ,nodePath,ih,List.cons_append,Fin.val_zero]

theorem get_actual (p n : ℕ) (j : Fin n) :
    (initialDecoderPaths p n)[j.val]'(by simpa only [initialDecoderPaths,decoderPaths_length] using j.isLt)=
      pathAt p j.val := by
  calc
    _ = List.replicate j.val (.output 0)++[.root (firstRoot p).val] :=
      get_path [.root (firstRoot p).val] j.isLt
    _ = pathAt p j.val := (pathAt_eq p j.val).symm

private theorem root_mem (hp : 1≤p) : firstRoot p∈rootIndices p := by
  have hi := firstRoot_interior hp
  simp only [rootIndices,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
  exact hi

private theorem in_frontier (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) :
    ∃ row∈ComparisonTableRead.frontier p l.length,row.1=(i,l) := by
  induction l with
  | nil =>
    refine ⟨((i,[]),Quadrature.fejer (gridN p) i),?_,rfl⟩
    change ((i,[]),Quadrature.fejer (gridN p) i)∈rootNodes p
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  | cons j l ih =>
    obtain ⟨a,ha,he⟩:=ih
    rw [List.length_cons,ComparisonTableRead.frontier,nextNodes]
    refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨(j,outputWeight p j),?_,rfl⟩⟩,?_⟩
    · exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩
    · change (a.1.1,j::a.1.2)=(i,j::l)
      rw [he]

/-- All cache entries actually used by the first-root decoder are
original published physical labels, in increasing depth, and none
coincides with the array's separate scalar-root seed. -/
theorem published (hp : 1≤p) {n j : ℕ} (h : j<n) :
    ∃ w,(pathAt p j,w)∈physicalWeights p (n+1) := by
  obtain ⟨a,ha,he⟩:=in_frontier (firstRoot p) (root_mem hp) (List.replicate n (0:Clock p))
  simp only [List.length_replicate] at ha
  obtain ⟨w,hw⟩:=ancestor_exact_physical_label ha h
  rw [he,List.drop_replicate,show n-(n-j)=j by omega] at hw
  exact ⟨w,hw⟩

private theorem length_pathAt (p j : ℕ) : (pathAt p j).length=j+1 := by
  rw [pathAt_eq,List.length_append,List.length_replicate,List.length_singleton]

def seedSlot (p n : ℕ) : Option (Fin n)→Fin (actualCount p (n+1))
  | none => rootSlot p (n+1)
  | some j => pickSlot (n+1) (pathAt p j.val)

theorem seedSlot_injective (hp : 1≤p) (n : ℕ) : Function.Injective (seedSlot p n) := by
  intro a b he
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have hv := congrArg Fin.val he
      simp only [seedSlot,rootSlot,pickSlot] at hv
      omega
  | some i =>
    cases b with
    | none =>
      have hv := congrArg Fin.val he
      simp only [seedSlot,rootSlot,pickSlot] at hv
      omega
    | some j =>
      obtain ⟨hi,hsᵢ⟩:=pickSlot_exact (published hp i.isLt)
      obtain ⟨hj,hsⱼ⟩:=pickSlot_exact (published hp j.isLt)
      have hv : (pickSlot (n+1) (pathAt p i.val)).val-1=
          (pickSlot (n+1) (pathAt p j.val)).val-1 := congrArg (fun z=>z.val-1) he
      have hᵢ : ((physicalWeights p (n+1))[(pickSlot (n+1) (pathAt p i.val)).val-1]?).map Prod.fst =
          some (pathAt p i.val) := by rw [List.getElem?_eq_getElem hi,Option.map_some,hsᵢ]
      have hⱼ : ((physicalWeights p (n+1))[(pickSlot (n+1) (pathAt p j.val)).val-1]?).map Prod.fst =
          some (pathAt p j.val) := by rw [List.getElem?_eq_getElem hj,Option.map_some,hsⱼ]
      have hPath : pathAt p i.val=pathAt p j.val := by
        rw [hv,hⱼ] at hᵢ
        exact (Option.some.inj hᵢ).symm
      have hl := congrArg List.length hPath
      have he' : i.val=j.val := by simpa only [length_pathAt,Nat.add_right_cancel_iff] using hl
      exact congrArg some (Fin.ext he')

end
end ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry
#print axioms ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry.get_actual
#print axioms ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry.seedSlot_injective
