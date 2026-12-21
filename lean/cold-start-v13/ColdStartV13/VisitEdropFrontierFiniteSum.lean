import ColdStartV13.VisitEdropFrontierNoDup

namespace ColdStartV13.VisitEdropFrontierFiniteSum
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitEdropFrontierNoDup
open ColdStartV13.ComparisonTableTree.Frame
open scoped BigOperators
noncomputable section
variable {p h : ℕ}

/-- Literal typed path carried by an original internal native node. -/
def physicalNode (w : N p h) : Node p := (w.val.2.1,rayPath w.val)

theorem physicalNode_injective : Function.Injective (physicalNode (p:=p) (h:=h)) := by
  intro a b hab
  apply key_injective
  exact congrArg (fun x : Node p=>ComparisonTableTree.Frame.nodePath x.1 x.2) hab

theorem physicalNode_mem (w : N p h) : physicalNode w∈allNodes p h := by
  apply (allNodes_mem _ _).2
  exact ⟨w.property.2,by simpa only [physicalNode,rayPath,List.length_ofFn] using w.property.1⟩

theorem physicalNode_surj_on {a : Node p} (ha : a∈allNodes p h) :
    ∃ w : N p h,physicalNode w=a := by
  obtain ⟨hi,hl⟩ := (allNodes_mem a.1 a.2).1 ha
  refine ⟨atNode a.1 hi a.2 hl,Prod.ext rfl ?_⟩
  exact VisitAncestralStack.rayPath_rayAt a.1 a.2 hl.le

/-- The complete actual internal node Finset has exactly the original
finite comparison list sum, with no node omitted or counted twice. -/
theorem sum_actual {E : Type*} [AddCommMonoid E] (f : Node p→E) :
    (∑ w : N p h,f (physicalNode w))=((allNodes p h).map f).sum := by
  classical
  let j : N p h ↪ Node p := ⟨physicalNode,physicalNode_injective⟩
  have hJ : Finset.univ.map j=(allNodes p h).toFinset := by
    ext a
    simp only [Finset.mem_map,Finset.mem_univ,true_and,List.mem_toFinset]
    exact ⟨fun ⟨w,hw⟩=>hw ▸ physicalNode_mem w,physicalNode_surj_on⟩
  rw [←List.sum_toFinset f (allNodes_nodup p h),←hJ,Finset.sum_map]
  rfl

end
end ColdStartV13.VisitEdropFrontierFiniteSum
#print axioms ColdStartV13.VisitEdropFrontierFiniteSum.sum_actual
