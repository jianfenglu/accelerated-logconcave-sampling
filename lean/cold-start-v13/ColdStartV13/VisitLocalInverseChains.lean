import ColdStartV13.ImplicitRowTensorSums
import ColdStartV13.ImplicitRowLinearSplit

open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML

namespace ColdStartV13.VisitLocalInverseChains
open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowStars
noncomputable section

universe u v
variable {A B : Type u}
variable {I : Type v} [Fintype I] [DecidableEq I]

abbrev TwoEnded (A : Type u) := Tensor (Bool ⊕ A) I
abbrev E (I : Type*) [Fintype I] := V I →L[ℝ] V I

def Coeff (Q : (A→V I)→E I) : TwoEnded (I:=I) A :=
  fun t=>Q (fun a=>basisDir (t (.inr a))) (basisDir (t (.inl true))) (t (.inl false))

def edge (close : Bool) (A : Type u) : ((PUnit.{1}⊕A)⊕PUnit.{1}) ≃ (Bool⊕A) where
  toFun
  | .inl (.inl _) => .inl (!close)
  | .inl (.inr a) => .inr a
  | .inr _ => .inl close
  invFun
  | .inl b => if b=close then .inr PUnit.unit else .inl (.inl PUnit.unit)
  | .inr a => .inl (.inr a)
  left_inv := by rintro ((i|a)|i)
                 · cases i; cases close <;> rfl
                 · rfl
                 · cases i; cases close <;> rfl
  right_inv := by rintro (b|a)
                  · cases b <;> cases close <;> rfl
                  · rfl

def openEdges (A B : Type u) : ((PUnit.{1}⊕A)⊕(PUnit.{1}⊕B)) ≃ (Bool⊕(A⊕B)) where
  toFun
  | .inl (.inl _) => .inl false
  | .inl (.inr a) => .inr (.inl a)
  | .inr (.inl _) => .inl true
  | .inr (.inr b) => .inr (.inr b)
  invFun
  | .inl false => .inl (.inl PUnit.unit)
  | .inl true => .inr (.inl PUnit.unit)
  | .inr (.inl a) => .inl (.inr a)
  | .inr (.inr b) => .inr (.inr b)
  left_inv := by rintro ((u|a)|(u|b)) <;> rfl
  right_inv := by rintro (b|(a|b))
                  · cases b <;> rfl
                  · rfl
                  · rfl

def chain {A B : Type u} (L : TwoEnded (I:=I) A) (R : TwoEnded (I:=I) B) :
    TwoEnded (I:=I) (A⊕B) :=
  rename (openEdges A B) (tensorJoin (rename (edge true A).symm L) (rename (edge false B).symm R))

def good [Fintype A] (G : (I→ℝ)→ℝ) (T : Tensor A I) (b : ℝ) :=
  allSplits T b ∧ allTests T (fun _=>G) b

omit [DecidableEq I] in
theorem good_rename [Fintype A] [Fintype B] (e : A ≃ B)
    {G : (I→ℝ)→ℝ} {T : Tensor A I} {b : ℝ} (h : good G T b) :
    good G (rename e T) b := ⟨allSplits_rename e h.1, allTests_rename e h.2⟩

omit [DecidableEq I] in
theorem good_chain {A B : Type u} [Fintype A] [Fintype B]
    {G : (I→ℝ)→ℝ} {L : TwoEnded (I:=I) A} {R : TwoEnded (I:=I) B}
    {l r : ℝ} (hl : 0≤l) (hr : 0≤r) (hL : good G L l) (hR : good G R r) :
    good G (chain L R) (l*r) := by
  have h₁ := good_rename (edge true A).symm hL
  have h₂ := good_rename (edge false B).symm hR
  apply good_rename (openEdges A B)
  refine ⟨allSplits_tensorJoin hl hr h₁.1 h₂.1,?_⟩
  have h := allTests_tensorJoin hl hr h₁.1 h₂.1 h₁.2 h₂.2
  intro j w
  cases j with
  | inl j => simpa only [Sum.elim_inl,one_mul] using h (.inl j) w
  | inr j => simpa only [Sum.elim_inr,one_mul] using h (.inr j) w

/-- Exact coefficient contraction of an ordered operator product.
The free axes retain their orientation, and the internal index is
contracted once using the orthonormal expansion of the real vector. -/
theorem chain_Coeff {A B : Type u} (L : (A→V I)→E I) (R : (B→V I)→E I) :
    chain (Coeff L) (Coeff R) = Coeff (fun v=>L (fun a=>v (.inl a))*R (fun b=>v (.inr b))) := by
  funext t
  let Q := L fun a => basisDir (t (.inr (.inl a)))
  let P := R fun b => basisDir (t (.inr (.inr b)))
  let y := P (basisDir (t (.inl true)))
  let ξ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) (t (.inl false))
  have h := congrArg (ξ.comp Q) (ColdStartV13.ImplicitRowStarCML.basisDir_sum y)
  simp only [map_sum,map_smul,comp_apply,smul_eq_mul] at h
  change (∑ k, Q (basisDir k) (t (.inl false))*y k)=(Q y) (t (.inl false))
  simpa only [ξ,PiLp.proj_apply,mul_comm] using h

def swapEnds (A : Type u) : (Bool⊕A) ≃ (Bool⊕A) :=
  Equiv.sumCongr ⟨Bool.not,Bool.not,by intro x; cases x <;> rfl,by intro x; cases x <;> rfl⟩ (Equiv.refl A)

private theorem basis_inner_apply (i : I) (w : V I) : inner ℝ (basisDir i) w=w i := by
  change inner ℝ (EuclideanSpace.single i (1:ℝ)) w=_
  simpa using EuclideanSpace.inner_single_left i (1:ℝ) w

theorem swapEnds_Coeff {A : Type u} (Q : (A→V I)→E I) :
    Coeff (fun w=>(Q w).adjoint)=rename (swapEnds A) (Coeff Q) := by
  funext t
  let A' := Q (fun a=>basisDir (t (.inr a)))
  change A'.adjoint (basisDir (t (.inl true))) (t (.inl false)) =
    A' (basisDir (t (.inl false))) (t (.inl true))
  rw [← basis_inner_apply,← basis_inner_apply,← adjoint_inner_left,
    adjoint_adjoint,real_inner_comm]
 
def leftUnit {A : Type u} : (PEmpty.{u+1}⊕A) ≃ A := Equiv.emptySum _ _
def rightUnit {A : Type u} : (A⊕PEmpty.{u+1}) ≃ A := Equiv.sumEmpty _ _

def M (L : E I) : TwoEnded (I:=I) (PEmpty.{u+1}) := Coeff (fun _=>L)

def left {A : Type u} (L : E I) (Q : TwoEnded (I:=I) A) : TwoEnded (I:=I) A :=
  rename (Equiv.sumCongr (Equiv.refl Bool) leftUnit) (chain (M L) Q)

def right {A : Type u} (Q : TwoEnded (I:=I) A) (R : E I) : TwoEnded (I:=I) A :=
  rename (Equiv.sumCongr (Equiv.refl Bool) rightUnit) (chain Q (M R))

theorem left_Coeff {A : Type u} (L : E I) (Q : (A→V I)→E I) :
    left L (Coeff Q)=Coeff (fun v=>L*Q v) := by
  unfold left M
  rw [chain_Coeff]
  rfl

theorem right_Coeff {A : Type u} (Q : (A→V I)→E I) (R : E I) :
    right (Coeff Q) R=Coeff (fun v=>Q v*R) := by
  unfold right M
  rw [chain_Coeff]
  rfl

theorem good_left {A : Type u} [Fintype A]
    {G : (I→ℝ)→ℝ} {L : E I} {Q : TwoEnded (I:=I) A}
    {l c : ℝ} (hl : 0≤l) (hc : 0≤c) (hL : good G (M L : TwoEnded (I:=I) (PEmpty.{u+1})) l) (hQ : good G Q c) :
    good G (left L Q) (l*c) :=
  good_rename _ (good_chain hl hc hL hQ)

theorem good_right {A : Type u} [Fintype A]
    {G : (I→ℝ)→ℝ} {Q : TwoEnded (I:=I) A} {R : E I}
    {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (hQ : good G Q c) (hR : good G (M R : TwoEnded (I:=I) (PEmpty.{u+1})) r) :
    good G (right Q R) (c*r) :=
  good_rename _ (good_chain hc hr hQ hR)

omit [DecidableEq I] in
theorem good_add [Fintype A] {G : (I→ℝ)→ℝ}
    {X Y : Tensor A I} {x y : ℝ} (hX : good G X x) (hY : good G Y y) :
    good G (fun t=>X t+Y t) (x+y) := by
  let T (b : Bool) := if b then Y else X
  let c (b : Bool) := if b then y else x
  have h (b : Bool) : good G (T b) (c b) := by cases b <;> assumption
  have he : linearCombination (fun _ : Bool=>1) T = (fun t=>X t+Y t) := by
    funext t
    simp [linearCombination,T,add_comm]
  rw [← he]
  refine ⟨?_,?_⟩
  · simpa only [Fintype.sum_bool,c,Bool.false_eq_true,ite_false,ite_true,abs_one,one_mul,add_comm] using
      allSplits_linearCombination (fun _ : Bool=>1) c T (fun b=>(h b).1)
  · intro i w
    exact ((allTests_linearCombination (fun _ : Bool=>1) T (fun _ _=>G) c (fun b=>(h b).2)) i w).trans_eq
      (by simp only [Fintype.sum_bool,c,Bool.false_eq_true,ite_false,ite_true,abs_one,one_mul]; ring)

theorem good_left_one_add {A : Type u} [Fintype A] {G : (I→ℝ)→ℝ} {L : E I}
    {Q : (A→V I)→E I} {l c : ℝ} (hl : 0≤l) (hc : 0≤c)
    (hL : good G (M L : TwoEnded (I:=I) (PEmpty.{u+1})) l) (hQ : good G (Coeff Q) c) :
    good G (Coeff (fun v=>(1+L)*Q v)) ((1+l)*c) := by
  have h := good_add hQ (good_left hl hc hL hQ)
  rw [left_Coeff] at h
  convert h using 1
  · funext t
    simp [Coeff,add_mul,add_apply,PiLp.add_apply]
  · ring

theorem good_right_one_add {A : Type u} [Fintype A] {G : (I→ℝ)→ℝ} {R : E I}
    {Q : (A→V I)→E I} {c r : ℝ} (hc : 0≤c) (hr : 0≤r)
    (hQ : good G (Coeff Q) c) (hR : good G (M R : TwoEnded (I:=I) (PEmpty.{u+1})) r) :
    good G (Coeff (fun v=>Q v*(1+R))) (c*(1+r)) := by
  have h := good_add hQ (good_right hc hr hQ hR)
  rw [right_Coeff] at h
  convert h using 1
  · funext t
    simp [Coeff,mul_add,add_apply,PiLp.add_apply]
  · ring

def toEnds (n : ℕ) : (PUnit.{1} ⊕ Fin (n+1)) ≃ (Bool⊕Fin n) where
  toFun
    | .inl _ => .inl false
    | .inr i => match finSuccEquivLast i with
      | none => .inl true
      | some j => .inr j
  invFun
    | .inl false => .inl PUnit.unit
    | .inl true => .inr (Fin.last n)
    | .inr j => .inr j.castSucc
  left_inv := by
    rintro (i|i)
    · rfl
    · refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  right_inv := by
    rintro (b|i)
    · cases b <;> simp
    · simp

@[simp] theorem toEnds_inl (n : ℕ) : toEnds n (.inl PUnit.unit)=.inl false := rfl
@[simp] theorem toEnds_last (n : ℕ) : toEnds n (.inr (Fin.last n))=.inl true := by
  simp [toEnds]
@[simp] theorem toEnds_castSucc (n : ℕ) (k : Fin n) : toEnds n (.inr k.castSucc)=.inr k := by
  simp [toEnds]

omit [DecidableEq I] in
theorem good_scale [Fintype A] {G : (I→ℝ)→ℝ} {T : Tensor A I} {c : ℝ}
    (a : ℝ) (h : good G T c) :
    good G (fun t=>a*T t) (|a| * c) := by
  let X := fun _ : PUnit.{1}=>T
  have he : linearCombination (fun _ : PUnit.{1}=>a) X = (fun t=>a*T t) := by
    funext t
    simp [linearCombination,X]
  rw [← he]
  refine ⟨?_,?_⟩
  · simpa only [Fintype.sum_unique] using
      allSplits_linearCombination (fun _ : PUnit.{1}=>a) (fun _=>c) X (fun _=>h.1)
  · intro i w
    exact ((allTests_linearCombination (fun _ : PUnit.{1}=>a) X (fun _ _=>G) (fun _=>c) (fun _=>h.2)) i w).trans_eq
      (by simp only [Fintype.sum_unique,one_mul]; ring)

theorem coeff_smul {A : Type u} (a : ℝ) (L : (A→V I)→E I) :
    Coeff (fun v=>a • L v)=(fun t=>a*Coeff L t) := by
  funext t
  simp [Coeff,smul_apply,PiLp.smul_apply]

theorem coeff_add {A : Type u} (L R : (A→V I)→E I) :
    Coeff (fun v=>L v+R v)=(fun t=>Coeff L t+Coeff R t) := by
  funext t
  simp [Coeff,add_apply,PiLp.add_apply]

theorem good_coeff_add [Fintype A] {G : (I→ℝ)→ℝ}
    {L R : (A→V I)→E I} {c₁ c₂ : ℝ}
    (hL : good G (Coeff L) c₁) (hR : good G (Coeff R) c₂) :
    good G (Coeff (fun v=>L v+R v)) (c₁+c₂) := by
  rw [coeff_add]
  exact good_add hL hR

theorem good_coeff_adjoint [Fintype A] {G : (I→ℝ)→ℝ}
    {L : (A→V I)→E I} {c : ℝ} (hL : good G (Coeff L) c) :
    good G (Coeff (fun v=>(L v).adjoint)) c := by
  rw [swapEnds_Coeff]
  exact good_rename _ hL

end
end ColdStartV13.VisitLocalInverseChains

#print axioms ColdStartV13.VisitLocalInverseChains.good_chain
#print axioms ColdStartV13.VisitLocalInverseChains.chain_Coeff
#print axioms ColdStartV13.VisitLocalInverseChains.swapEnds_Coeff

#print axioms ColdStartV13.VisitLocalInverseChains.good_left_one_add
#print axioms ColdStartV13.VisitLocalInverseChains.good_right_one_add
