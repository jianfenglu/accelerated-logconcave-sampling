import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Factorial.Basic
namespace ColdStartV13.SignedAngularDerivativeTree

/-- Formal parameter derivative terms. Integration and ∇δ preserve
the expression structure. Atoms include physical spatial jets,
signed gains, and base inverse factors. -/
inductive Tree (A:Type*) where
  | atom : A→Tree A
  | product : Tree A→Tree A→Tree A
  | integrate : Tree A→Tree A
  | gradDiv : Tree A→Tree A

variable {A:Type*}
open Tree

def size : Tree A→ℕ
  | atom _ => 1
  | product p q => size p+size q+1
  | integrate p => size p+1
  | gradDiv p => size p+1

def divergenceCount : Tree A→ℕ
  | atom _ => 0
  | product p q => divergenceCount p+divergenceCount q
  | integrate p => divergenceCount p
  | gradDiv p => divergenceCount p+1

def differentiate (atoms:A→List (Tree A)) : Tree A→List (Tree A)
  | atom a => atoms a
  | product p q => ((differentiate atoms p).map (fun t=>product t q))++
      ((differentiate atoms q).map (fun t=>product p t))
  | integrate p => (differentiate atoms p).map integrate
  | gradDiv p => (differentiate atoms p).map gradDiv

theorem differentiate_len (atoms:A→List (Tree A)) (N:ℕ) (h:∀a,(atoms a).length≤N) (T:Tree A):
    (differentiate atoms T).length≤N*size T:=by
  induction T with
  | atom a => simpa [differentiate,size] using h a
  | product p q hp hq =>
    simp only [differentiate,List.length_append,List.length_map,size,Nat.mul_add]
    omega
  | integrate p hp =>simp only [differentiate,List.length_map,size,Nat.mul_add];omega
  | gradDiv p hp =>simp only [differentiate,List.length_map,size,Nat.mul_add];omega

theorem differentiate_size (atoms:A→List (Tree A)) (M:ℕ)
    (h:∀a t,t∈atoms a→size t≤1+M) (T T':Tree A) (ht:T'∈differentiate atoms T):
    size T'≤size T+M:=by
  induction T generalizing T' with
  | atom a =>exact h a T' ht
  | product p q hp hq =>
    simp only [differentiate,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · have hb:=hp _ hu; simp only [size]; omega
    · have hb:=hq _ hu; simp only [size]; omega
  | integrate p hp =>
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    have hb:=hp _ hu; simp only [size]; omega
  | gradDiv p hp =>
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    have hb:=hp _ hu; simp only [size]; omega

/-- Exactly one extra Gaussian divergence can be introduced by one
ordinary parameter derivative. All other divergence nodes survive
commutation unchanged. -/
theorem differentiate_divergences (atoms:A→List (Tree A))
    (h:∀a t,t∈atoms a→divergenceCount t≤1) (T T':Tree A) (ht:T'∈differentiate atoms T):
    divergenceCount T'≤divergenceCount T+1:=by
  induction T generalizing T' with
  | atom a =>exact h a T' ht
  | product p q hp hq =>
    simp only [differentiate,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · have hb:=hp _ hu; simp only [divergenceCount]; omega
    · have hb:=hq _ hu; simp only [divergenceCount]; omega
  | integrate p hp =>
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (show divergenceCount u≤divergenceCount p+1 from hp u hu)
  | gradDiv p hp =>
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    have hb:=hp _ hu; simp only [divergenceCount]; omega

def tape (atoms:A→List (Tree A)) (T:Tree A) : ℕ→List (Tree A)
  | 0=>[T]
  | k+1=>(tape atoms T k).flatMap (differentiate atoms)

theorem tape_size (atoms:A→List (Tree A)) (M:ℕ)
    (h:∀a t,t∈atoms a→size t≤1+M) (T:Tree A) (k:ℕ) (T':Tree A)
    (ht:T'∈tape atoms T k):size T'≤size T+k*M:=by
  induction k generalizing T' with
  | zero =>
    simp [tape] at ht
    simp [ht]
  | succ k ih =>
    obtain ⟨u,hu,ht⟩:=List.mem_flatMap.mp ht
    have h₁:=differentiate_size atoms M h u T' ht
    have hb := Nat.add_le_add_right (ih u hu) M
    have hc : size T + (k+1)*M = size T+k*M+M :=by rw [Nat.succ_mul,Nat.add_assoc]
    rw [hc]
    exact Nat.le_trans h₁ hb

theorem tape_divergences (atoms:A→List (Tree A))
    (h:∀a t,t∈atoms a→divergenceCount t≤1) (T:Tree A) (k:ℕ) (T':Tree A)
    (ht:T'∈tape atoms T k):divergenceCount T'≤divergenceCount T+k:=by
  induction k generalizing T' with
  | zero =>
    simp [tape] at ht
    simp [ht]
  | succ k ih =>
    obtain ⟨u,hu,ht⟩:=List.mem_flatMap.mp ht
    exact Nat.le_trans (differentiate_divergences atoms h u T' ht) (Nat.add_le_add_right (ih u hu) 1)

/-- Upper bound by a fixed branching envelope for all steps up to
order k. No vector-space dimension appears in the term count. -/
theorem tape_count (atoms:A→List (Tree A)) (M N:ℕ)
    (hN:∀a,(atoms a).length≤N) (hM:∀a t,t∈atoms a→size t≤1+M)
    (T:Tree A) (k:ℕ):
    (tape atoms T k).length≤(N*(size T+k*M))^k:=by
  have hstep(t:ℕ)(ht:t≤k):(tape atoms T t).length≤(N*(size T+k*M))^t:=by
    induction t with
    | zero=>rfl
    | succ t ih=>
      let K:=N*(size T+k*M)
      have hcap(u:Tree A)(hu:u∈tape atoms T t):(differentiate atoms u).length≤K:=
        Nat.le_trans (differentiate_len atoms N hN u) (Nat.mul_le_mul_left N
          (Nat.le_trans (tape_size atoms M hM T t u hu)
            (Nat.add_le_add_left (Nat.mul_le_mul_right M (Nat.le_of_succ_le ht)) _)))
      have hBound (L:List (Tree A)) (hL:∀u∈L,(differentiate atoms u).length≤K):
          (L.flatMap (differentiate atoms)).length≤L.length*K:=by
        induction L with
        | nil=>simp
        | cons u L ihL=>
          rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
          rw [Nat.add_comm (L.length*K) K]
          exact Nat.add_le_add (hL u List.mem_cons_self) (ihL fun v hv=>hL v (List.mem_cons_of_mem u hv))
      calc
        _ ≤ (tape atoms T t).length*K:=hBound _ hcap
        _ ≤ K^t*K:=Nat.mul_le_mul_right K (ih (Nat.le_of_succ_le ht))
        _ = _:=by change K^t*K=K^(t+1); exact (Nat.pow_succ _ _).symm
  exact hstep k le_rfl
end ColdStartV13.SignedAngularDerivativeTree
#print axioms ColdStartV13.SignedAngularDerivativeTree.tape_count
#print axioms ColdStartV13.SignedAngularDerivativeTree.tape_divergences

