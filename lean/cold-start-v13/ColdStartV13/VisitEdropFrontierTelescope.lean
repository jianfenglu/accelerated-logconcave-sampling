import ColdStartV13.VisitEdropFrontierNoDup

namespace ColdStartV13.VisitEdropFrontierTelescope
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableRead ColdStartV13.VisitEdropFrontierWeights
open ColdStartV13.VisitEdropFrontierNoDup
open ColdStartV13.ComparisonTableTree.Frame
open scoped BigOperators
noncomputable section
variable {p : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

def meanChild (f : Node p→E) (a : Node p) : E :=
  ∑ j : Clock p,outputWeight p j • f (a.1,j::a.2)

def weighted (s : List (TypedWeighted p)) (f : Node p→E) : E :=
  (s.map fun a=>a.2 • f a.1).sum

omit [Module ℝ E] in
private theorem sum_flat_map {α β : Type*} (s : List α) (t : α→List β) (f : β→E) :
    ((s.flatMap t).map f).sum=(s.map (fun w=>((t w).map f).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons,ih]

/-- Shifting the actual frozen frontier by one level applies exactly
the physical weighted child mean, at every supported node. -/
theorem weighted_next (s : List (TypedWeighted p)) (f : Node p→E) :
    weighted (nextNodes p s) f=weighted s (meanChild f) := by
  unfold weighted nextNodes
  rw [sum_flat_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [localWeights,List.map_map]
  rw [←Fin.sum_univ_def]
  change (∑ j : Clock p,(a.2*outputWeight p j) • f (a.1.1,j::a.1.2)) =
    a.2 • (∑ j : Clock p,outputWeight p j • f (a.1.1,j::a.1.2))
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _=>mul_smul a.2 (outputWeight p j) (f (a.1.1,j::a.1.2)))

theorem weighted_sub (s : List (TypedWeighted p)) (f g : Node p→E) :
    weighted s (fun a=>f a-g a)=weighted s f-weighted s g := by
  induction s with
  | nil => simp [weighted]
  | cons a s ih =>
    change a.2 • (f a.1-g a.1)+weighted s (fun a=>f a-g a)=
      a.2 • f a.1+weighted s f-(a.2 • g a.1+weighted s g)
    rw [ih,smul_sub]
    abel

def increment (f : Node p→E) (a : Node p) : E :=
  nodeWeight a.1 a.2 • (f a-meanChild f a)

/-- The actual original local clock changes at one level contribute
its force sum less that of exactly the next frontier. -/
theorem one_level (n : ℕ) (f : Node p→E) :
    ((nodes p n).map (increment f)).sum=
      weighted (frontier p n) f-weighted (frontier p (n+1)) f := by
  have hEq : (nodes p n).map (increment f)=
      (frontier p n).map (fun a=>a.2 • (f a.1-meanChild f a.1)) := by
    unfold nodes
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    change nodeWeight a.1.1 a.1.2 • (f a.1-meanChild f a.1)=_
    rw [((frontier_spec n a.1.1 a.1.2 a.2).1 ha).2.2]
  rw [hEq]
  change weighted (frontier p n) (fun a=>f a-meanChild f a)=
    weighted (frontier p n) f-weighted (nextNodes p (frontier p n)) f
  rw [weighted_sub,weighted_next]

/-- The actual original full local force telescope, across exactly
the no-duplicate list of physical internal parents. No approximate
quadrature or clock inflation is present. -/
theorem actual (h : ℕ) (f : Node p→E) :
    ((allNodes p h).map (increment f)).sum=
      weighted (frontier p 0) f-weighted (frontier p h) f := by
  induction h with
  | zero => simp [allNodes]
  | succ h ih =>
    have hs : allNodes p (h+1)=allNodes p h++nodes p h := by
      unfold allNodes
      rw [List.range_succ,List.flatMap_append]
      simp
    rw [hs,List.map_append,List.sum_append,ih,one_level]
    abel

end
end ColdStartV13.VisitEdropFrontierTelescope
#print axioms ColdStartV13.VisitEdropFrontierTelescope.one_level
#print axioms ColdStartV13.VisitEdropFrontierTelescope.actual
