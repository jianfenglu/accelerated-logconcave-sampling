import ColdStartV13.V13SignedAngularDerivativeTree
open ColdStartV13.SignedAngularDerivativeTree
namespace ColdStartV13.SignedAngularBranching
noncomputable section

/-- Labels for the exact gain recursive operations; this module
checks their branching and derivative budget, not operator norms. -/
inductive Atom where
  | B | Bt | J | Jt | gain : ℕ→Atom | gainT : ℕ→Atom | tangent : ℕ→Atom | tangentT : ℕ→Atom
  | center | centerT | fixed
abbrev Tr:=SignedAngularDerivativeTree.Tree Atom
def node:=SignedAngularDerivativeTree.Tree.atom (A:=Atom)
def fold : List Tr→Tr
  | []=>node .fixed
  | [T]=>T
  | T::U::l=>.product T (fold (U::l))

/-- The center term and two terms of the skew difference. Both
time legs can be taken as one additive integral of the piecewise
velocity; the cut is fixed while differentiating in z. -/
def source : List Tr :=
  [fold [node .B,node .J,node .center,node (.tangentT 0),node .Jt],
   fold [node .B,.integrate (fold [node .J,node (.tangent 0),node .B,node .J,node .center,node (.gainT 0),node .Jt])],
   fold [node .fixed,node .B,.integrate (fold [node .J,node (.gain 0),node .B,node .J,node .center,node (.tangentT 0),node .Jt])]]

def adjointSource : List Tr :=
  [fold [node .J,node (.tangent 0),node .centerT,node .Jt,node .Bt],
   fold [.integrate (fold [node .J,node (.gain 0),node .centerT,node .Jt,node .Bt,node (.tangentT 0),node .Jt]),node .Bt],
   fold [.integrate (fold [node .J,node (.tangent 0),node .centerT,node .Jt,node .Bt,node (.gainT 0),node .Jt]),node .Bt,node .fixed]]

def dAtoms : Atom→List Tr
 | .B=>source.map (.gradDiv)
 | .Bt=>adjointSource.map (.gradDiv)
 | .J=>[fold [node .J,.integrate (fold [node (.gain 1),node .B]),node .J]] ++
      source.map (fun P=>fold [node .J,.integrate (fold [node (.gain 0),.gradDiv P]),node .J])
 | .Jt=>[fold [node .Jt,.integrate (fold [node .Bt,node (.gainT 1)]),node .Jt]] ++
      adjointSource.map (fun P=>fold [node .Jt,.integrate (fold [.gradDiv P,node (.gainT 0)]),node .Jt])
 | .gain n=>[node (.gain (n+1))]
 | .gainT n=>[node (.gainT (n+1))]
 | .tangent n=>[node (.tangent (n+1))]
 | .tangentT n=>[node (.tangentT (n+1))]
 | .center=>[]
 | .centerT=>[]
 | .fixed=>[]

theorem step_len (a:Atom):(dAtoms a).length≤4:=by
  cases a <;> first | decide | (change 1 ≤ 4; decide)

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem step_size (a:Atom)(T:Tr)(h:T∈dAtoms a):size T≤1+32:=by
  cases a <;> simp only [dAtoms,source,adjointSource,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals
    first
    | contradiction
    | rcases h with rfl|rfl|rfl|rfl <;> decide
    | rcases h with rfl|rfl|rfl <;> decide
    | subst T; change 1 ≤ 1+32; omega

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem step_divergence (a:Atom)(T:Tr)(h:T∈dAtoms a):divergenceCount T≤1:=by
  cases a <;> simp only [dAtoms,source,adjointSource,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals
    first
    | contradiction
    | rcases h with rfl|rfl|rfl|rfl <;> decide
    | rcases h with rfl|rfl|rfl <;> decide
    | subst T; change 0 ≤ (1:ℕ); omega

theorem source_sizes (T:Tr) (h:T∈source):size T≤18 ∧ divergenceCount T=0:=by
  simp only [source,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem signed_tape_shape (T:Tr) (h:T∈source) (k:ℕ):
    (tape dAtoms T k).length≤(4*(18+32*k))^k ∧
    (∀ R∈tape dAtoms T k,size R≤18+32*k ∧ divergenceCount R≤k):=by
  have hT:=source_sizes T h
  refine ⟨?_,?_⟩
  · have h₀:=tape_count dAtoms 32 4 step_len step_size T k
    have h₁ : 4*(size T+k*32)≤4*(18+32*k):=by
      rw [Nat.mul_comm 32 k]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hT.1 _)
    exact Nat.le_trans h₀ (Nat.pow_le_pow_left h₁ _)
  · intro E he
    refine ⟨?_,?_⟩
    · have hE:=tape_size dAtoms 32 step_size T k E he
      have hx:18+k*32=18+32*k:=by rw [Nat.mul_comm k 32]
      rw [←hx]
      exact Nat.le_trans hE (Nat.add_le_add_right hT.1 _)
    · have hE:=tape_divergences dAtoms step_divergence T k E he
      simpa [hT.2] using hE
end
end ColdStartV13.SignedAngularBranching
#print axioms ColdStartV13.SignedAngularBranching.signed_tape_shape

